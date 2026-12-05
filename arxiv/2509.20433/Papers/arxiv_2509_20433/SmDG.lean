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

public import Papers.arxiv_2509_20433.CanonicalDefs
import Mathlib.Order.Preorder.Finite

/-!
# Selected-Marginalized Directed Graphs, Liftability, and Inverse Projection

This module develops the theory of selected-marginalized directed graphs (smDGs) from Section 5 of
`arXiv:2509.20433` under standard Lean axioms: finite `IndependenceSystem` maximal-face API,
right-inverse projection `slpOfGraph_canGraph_eq`, liftability and cycle characterizations, and the
counterexample and sharp repaired left-inverse theorem for `can ∘ slp`.

## Main declarations

- `Papers.«arxiv-2509.20433».IndependenceSystem.exists_maximalFaces_superset`,
  `Papers.«arxiv-2509.20433».IndependenceSystem.exists_nonemptyMaxFaces_superset`,
  `Papers.«arxiv-2509.20433».IndependenceSystem.eq_iff_nonemptyMaxFaces_eq`
- `Papers.«arxiv-2509.20433».slpOfGraph_eq_of_nonVisIso`,
  `Papers.«arxiv-2509.20433».slp_eq_slpOfGraph_of_isCanonicalDAG`,
  `Papers.«arxiv-2509.20433».SmDG.canGraph_isToSpecial`,
  `Papers.«arxiv-2509.20433».slpOfGraph_canGraph_eq`
- `Papers.«arxiv-2509.20433».SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic`,
  `Papers.«arxiv-2509.20433».SmDG.isLiftable_iff_forall_cycle_exists_specialEdge`
- `Papers.«arxiv-2509.20433».figObsOrDo1`, `Papers.«arxiv-2509.20433».figObsOrDo2`,
  `Papers.«arxiv-2509.20433».isCanonicalDAG_figObsOrDo1`,
  `Papers.«arxiv-2509.20433».prop6_counterexample_figObsOrDo1`
- `Papers.«arxiv-2509.20433».canDAG_slp_rmvRed_nonVisIso`,
  `Papers.«arxiv-2509.20433».canGraph_slp_nonVisIso`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec:smDGs`: Proposition 6
  (`prop:inverse_slp_inverts_slp`) and Proposition 7 (`prop:acyclic-canonical-dag`).
- `arXiv:2509.20433`, `supp_arXiv.tex`, Section `app_obs_or_do`: Figures `fig_obs_or_do1` and
  `fig_obs_or_do2`.

## Formalization notes

- Proposition 6 (`prop:inverse_slp_inverts_slp`, `smdag_arXiv.tex:1113-1133`): `can(slp(D))` need
  not be isomorphic to canonical `D` without applying `RmvRedS ∘ RmvRedM` after `can`, as witnessed
  on `figObsOrDo1` (`prop6_counterexample_figObsOrDo1`); `canDAG_slp_rmvRed_nonVisIso` and
  `canGraph_slp_nonVisIso` establish the sharp repaired left-inverse theorem.
-/

public section

namespace Papers.arxiv_2509_20433

universe u

/-! ### Finite independence systems, `slpOfGraph`, and `SmDG.canGraph` -/

/-- Every face of an independence system over a finite vertex set lies in a maximal face. -/
theorem IndependenceSystem.exists_maximalFaces_superset {V : Type u} [Finite V]
    (B : IndependenceSystem V) {A : Set V} (hA : A ∈ B) : ∃ M ∈ B.maximalFaces, A ⊆ M :=
  let ⟨M, hAM, hmax⟩ := Finite.exists_le_maximal hA
  ⟨M, IndependenceSystem.mem_maximalFaces_iff.mpr hmax, hAM⟩

/-- Every nonempty face of a finite independence system lies in a nonempty maximal face. -/
theorem IndependenceSystem.exists_nonemptyMaxFaces_superset {V : Type u} [Finite V]
    (B : IndependenceSystem V) {A : Set V} (hA : A ∈ B) (hne : A.Nonempty) :
    ∃ M ∈ B.nonemptyMaxFaces, A ⊆ M :=
  let ⟨M, hM, hAM⟩ := B.exists_maximalFaces_superset hA
  ⟨M, IndependenceSystem.mem_nonemptyMaxFaces_iff.mpr ⟨hM, hne.mono hAM⟩, hAM⟩

private lemma nonemptyMaxFaces_mem_and_max {V : Type u} {B : IndependenceSystem V} {M : Set V}
    (h : M ∈ B.nonemptyMaxFaces) : Maximal (· ∈ B) M ∧ M.Nonempty := by
  rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff] at h
  exact h

/-- Over a finite vertex set, independence systems are determined by their nonempty maximal
faces. -/
theorem IndependenceSystem.eq_iff_nonemptyMaxFaces_eq {V : Type u} [Finite V]
    {B₁ B₂ : IndependenceSystem V} : B₁ = B₂ ↔ B₁.nonemptyMaxFaces = B₂.nonemptyMaxFaces := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ IndependenceSystem.ext (Set.ext fun A ↦ ?_)⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ B₂.empty_mem, fun _ ↦ B₁.empty_mem⟩
  · exact ⟨fun hA ↦ let ⟨M, hM, hAM⟩ := B₁.exists_nonemptyMaxFaces_superset hA hne
      B₂.subset_mem (nonemptyMaxFaces_mem_and_max (B := B₂) (h ▸ hM)).1.prop hAM,
      fun hA ↦ let ⟨M, hM, hAM⟩ := B₂.exists_nonemptyMaxFaces_superset hA hne
      B₁.subset_mem (nonemptyMaxFaces_mem_and_max (B := B₁) (h.symm ▸ hM)).1.prop hAM⟩

/-- Isomorphic causal graphs (fixing visible vertices) have identical `slpOfGraph`. -/
theorem slpOfGraph_eq_of_nonVisIso {V : Type u} {G₁ G₂ : CausalGraph V}
    (h : Nonempty (G₁.NonVisIso G₂)) : slpOfGraph G₁ = slpOfGraph G₂ := by
  rcases h with ⟨e⟩
  have mapDir : ∀ {H₁ H₂ : CausalGraph V} (f : H₁.NonVisIso H₂) {a b : V},
      (slpOfGraph H₁).dirGraph.Adj a b → (slpOfGraph H₂).dirGraph.Adj a b := by
    rintro H₁ H₂ f a b (hab | ⟨m, s, has, hms, hmb⟩)
    · exact Or.inl ((f.adj_iff (.vis a) (.vis b)).mpr hab)
    · exact Or.inr ⟨f.equivM m, f.equivS s, (f.adj_iff (.vis a) (.sel s)).mpr has,
        (f.adj_iff (.marg m) (.sel s)).mpr hms, (f.adj_iff (.marg m) (.vis b)).mpr hmb⟩
  have hM : ∀ {H₁ H₂ : CausalGraph V} (f : H₁.NonVisIso H₂) (m : H₁.M),
      H₂.visChildrenMarg (f.equivM m) = H₁.visChildrenMarg m := fun f m ↦ Set.ext fun v ↦
    CausalGraph.mem_visChildrenMarg_iff.trans
      ((f.adj_iff (.marg m) (.vis v)).trans CausalGraph.mem_visChildrenMarg_iff.symm)
  have hS : ∀ {H₁ H₂ : CausalGraph V} (f : H₁.NonVisIso H₂) (s : H₁.S),
      H₂.visParentsSel (f.equivS s) = H₁.visParentsSel s := fun f s ↦ Set.ext fun v ↦
    CausalGraph.mem_visParentsSel_iff.trans
      ((f.adj_iff (.vis v) (.sel s)).trans CausalGraph.mem_visParentsSel_iff.symm)
  have hrangeM : Set.range G₁.visChildrenMarg = Set.range G₂.visChildrenMarg := Set.ext fun A ↦
    ⟨fun ⟨m, hm⟩ ↦ ⟨e.equivM m, (hM e m).trans hm⟩,
     fun ⟨m, hm⟩ ↦ ⟨e.symm.equivM m, (hM e.symm m).trans hm⟩⟩
  have hrangeS : Set.range G₁.visParentsSel = Set.range G₂.visParentsSel := Set.ext fun A ↦
    ⟨fun ⟨s, hs⟩ ↦ ⟨e.equivS s, (hS e s).trans hs⟩,
     fun ⟨s, hs⟩ ↦ ⟨e.symm.equivS s, (hS e.symm s).trans hs⟩⟩
  refine SmDG.ext (Digraph.ext (funext fun a ↦ funext fun b ↦ propext ⟨mapDir e, mapDir e.symm⟩))
    (IndependenceSystem.ext (Set.ext fun A ↦ ?_)) (IndependenceSystem.ext (Set.ext fun A ↦ ?_))
  · change A ∈ IndependenceSystem.ofGenerator (Set.range G₁.visChildrenMarg) ↔
      A ∈ IndependenceSystem.ofGenerator (Set.range G₂.visChildrenMarg); rw [hrangeM]
  · change A ∈ IndependenceSystem.ofGenerator (Set.range G₁.visParentsSel) ↔
      A ∈ IndependenceSystem.ofGenerator (Set.range G₂.visParentsSel); rw [hrangeS]

/-- For any canonical DAG `D`, `slp D` agrees with `slpOfGraph D.toCausalGraph`. -/
theorem slp_eq_slpOfGraph_of_isCanonicalDAG {V : Type u} [Fintype V] {D : CausalDAG V}
    (h : IsCanonicalDAG D) : slp D = slpOfGraph D.toCausalGraph :=
  let ⟨e⟩ := isCanonicalDAG_def D ▸ h; (slp_def D).trans (slpOfGraph_eq_of_nonVisIso ⟨e.symm⟩)

/-- For every smDG `G`, its canonical graph `G.canGraph` satisfies `IsToSpecial`. -/
theorem SmDG.canGraph_isToSpecial {V : Type u} [Fintype V] (G : SmDG V) :
    G.canGraph.IsToSpecial := by
  refine ⟨⟨⟨CausalGraph.isExogTerm_def G.canGraph ▸ ⟨fun u _ h ↦ ?_, fun _ w h ↦ ?_⟩,
    fun m₁ m₂ ⟨s, h₁, h₂⟩ ↦ ?_, fun s₁ s₂ ⟨m, h₁, h₂⟩ ↦ ?_⟩,
    fun m s hms ↦ ?_⟩, fun a b ⟨hord, ⟨s, hs⟩, ⟨m, hm⟩⟩ ↦ ?_⟩
  · rcases u with _ | (_ | _) | (_ | _) <;> exact h
  · rcases w with _ | (_ | _) | (_ | _) <;> exact h
  · rcases m₁ with e₁ | _ <;> rcases m₂ with e₂ | _ <;> rcases s with _ | _ <;>
      first | exact congrArg Sum.inl (h₁.trans h₂.symm) | exact h₁.elim | exact h₂.elim
  · rcases s₁ with e₁ | _ <;> rcases s₂ with e₂ | _ <;> rcases m with _ | _ <;>
      first | exact congrArg Sum.inl (h₁.symm.trans h₂) | exact h₁.elim | exact h₂.elim
  · rcases m with e | _ <;> rcases s with e' | _ <;> try exact hms.elim
    have hee : e = e' := hms; subst hee
    exact ⟨hms,
      ⟨e.1.1, (CausalGraph.mem_visParentsSel_iff (G := G.canGraph)).mpr rfl,
        fun _ ha ↦ (CausalGraph.mem_visParentsSel_iff (G := G.canGraph)).mp ha⟩,
      ⟨e.1.2, (CausalGraph.mem_visChildrenMarg_iff (G := G.canGraph)).mpr rfl,
        fun _ hb ↦ (CausalGraph.mem_visChildrenMarg_iff (G := G.canGraph)).mp hb⟩⟩
  · have ha : {a} ∈ G.selSys := match s, hs with
      | .inl e, h => (show a = e.1.1 from h) ▸ (G.isSpecialEdge_iff.mp e.2).2.1
      | .inr B, h => G.selSys.subset_mem (nonemptyMaxFaces_mem_and_max B.2).1.prop
          (Set.singleton_subset_iff.mpr h)
    have hb : {b} ∈ G.margSys := match m, hm with
      | .inl e, h => (show b = e.1.2 from h) ▸ (G.isSpecialEdge_iff.mp e.2).2.2
      | .inr A, h => G.margSys.subset_mem (nonemptyMaxFaces_mem_and_max A.2).1.prop
          (Set.singleton_subset_iff.mpr h)
    exact (G.isOrdinaryEdge_iff.mp hord).2 ⟨ha, hb⟩

private lemma ofGenerator_sum_faces_eq {V : Type u} [Finite V] {E : Type u}
    (sys : IndependenceSystem V) (ep : E → V) (hep : ∀ e, {ep e} ∈ sys)
    (g : E ⊕ {M : Set V // M ∈ sys.nonemptyMaxFaces} → Set V)
    (hgL : ∀ e, g (.inl e) = {ep e}) (hgR : ∀ M, g (.inr M) = M.1) :
    IndependenceSystem.ofGenerator (Set.range g) = sys :=
  IndependenceSystem.ext <| Set.ext fun A ↦ by
    change A ∈ IndependenceSystem.ofGenerator (Set.range g) ↔ A ∈ sys
    rw [IndependenceSystem.mem_ofGenerator_iff]
    refine ⟨?_, fun hA ↦ ?_⟩
    · rintro (rfl | ⟨_, ⟨e | M, rfl⟩, hAC⟩)
      · exact sys.empty_mem
      · exact sys.subset_mem (hep e) (hgL e ▸ hAC)
      · exact sys.subset_mem (nonemptyMaxFaces_mem_and_max M.2).1.prop (hgR M ▸ hAC)
    · rcases A.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · obtain ⟨M, hM, hAM⟩ := sys.exists_nonemptyMaxFaces_superset hA hne
        exact Or.inr ⟨M, ⟨.inr ⟨M, hM⟩, hgR ⟨M, hM⟩⟩, hAM⟩

/-- Selected-latent projection is a right inverse to `SmDG.canGraph`:
`slpOfGraph G.canGraph = G`. -/
theorem slpOfGraph_canGraph_eq {V : Type u} [Fintype V] (G : SmDG V) :
    slpOfGraph G.canGraph = G := by
  refine SmDG.ext (Digraph.ext (funext fun a ↦ funext fun b ↦ propext ?_))
    (ofGenerator_sum_faces_eq G.margSys (fun e : G.SpecialEdgeType ↦ e.1.2)
      (fun e ↦ (G.isSpecialEdge_iff.mp e.2).2.2) G.canGraph.visChildrenMarg
      (fun _ ↦ Set.ext fun _ ↦ CausalGraph.mem_visChildrenMarg_iff (G := G.canGraph))
      (fun _ ↦ Set.ext fun _ ↦ CausalGraph.mem_visChildrenMarg_iff (G := G.canGraph)))
    (ofGenerator_sum_faces_eq G.selSys (fun e : G.SpecialEdgeType ↦ e.1.1)
      (fun e ↦ (G.isSpecialEdge_iff.mp e.2).2.1) G.canGraph.visParentsSel
      (fun _ ↦ Set.ext fun _ ↦ CausalGraph.mem_visParentsSel_iff (G := G.canGraph))
      (fun _ ↦ Set.ext fun _ ↦ CausalGraph.mem_visParentsSel_iff (G := G.canGraph)))
  change (G.IsOrdinaryEdge a b ∨ ∃ (m : G.canGraph.M) (s : G.canGraph.S),
      G.canGraph.graph.Adj (.vis a) (.sel s) ∧ G.canGraph.graph.Adj (.marg m) (.sel s) ∧
      G.canGraph.graph.Adj (.marg m) (.vis b)) ↔ G.dirGraph.Adj a b
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro (hord | ⟨e | _, e' | _, has, hms, hmb⟩) <;> try exact hms.elim
    · exact (G.isOrdinaryEdge_iff.mp hord).1
    · have hee : e = e' := hms; subst hee
      exact (show a = e.1.1 from has) ▸ (show b = e.1.2 from hmb) ▸ (G.isSpecialEdge_iff.mp e.2).1
  · by_cases hsp : {a} ∈ G.selSys ∧ {b} ∈ G.margSys
    · have he : G.IsSpecialEdge a b := G.isSpecialEdge_iff.mpr ⟨hab, hsp.1, hsp.2⟩
      exact Or.inr ⟨.inl ⟨(a, b), he⟩, .inl ⟨(a, b), he⟩, rfl, rfl, rfl⟩
    · exact Or.inl (G.isOrdinaryEdge_iff.mpr ⟨hab, hsp⟩)

/-! ### Proposition 7: Liftability and cycle characterization (`prop:acyclic-canonical-dag`) -/

/-- An smDG `G` is liftable iff its ordinary-edge digraph `{ Adj := G.IsOrdinaryEdge }` is
acyclic. -/
theorem SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic {V : Type u} [Fintype V] (G : SmDG V) :
    G.IsLiftable ↔ ({ Adj := G.IsOrdinaryEdge } : Digraph V).IsAcyclic := by
  rw [SmDG.isLiftable_iff]
  refine ⟨fun hG ↦ Digraph.Hom.isAcyclic_of_codomain
    { toFun := CausalVertex.vis, map_rel' := fun h ↦ h } hG, fun hOrd ↦ ?_⟩
  exact isAcyclic_of_source_marg_sink_sel
    (fun u _ h ↦ by rcases u with _ | (_ | _) | (_ | _) <;> exact h)
    (fun _ w h ↦ by rcases w with _ | (_ | _) | (_ | _) <;> exact h) hOrd (fun _ _ h ↦ h)

/-- An smDG `G` is liftable iff every directed cycle in `G` contains at least one edge `a → b`
with `a ∈ ⋃₀ G.selSys.faces` and `b ∈ ⋃₀ G.margSys.faces`. -/
theorem SmDG.isLiftable_iff_forall_cycle_exists_specialEdge {V : Type u} [Fintype V]
    (G : SmDG V) :
    G.IsLiftable ↔ ∀ (v : V) (c : TauCeti.ArrowWalk G.dirGraph.AdjHom v v), c.IsCycle →
      ∃ e ∈ c.arrows, e.1 ∈ ⋃₀ G.selSys.faces ∧ e.2.1 ∈ ⋃₀ G.margSys.faces := by
  classical
  have hsU : ∀ x : V, x ∈ ⋃₀ G.selSys.faces ↔ {x} ∈ G.selSys := fun x ↦
    Set.mem_sUnion.trans (G.selSys.exists_mem_iff_singleton_mem x)
  have hmU : ∀ x : V, x ∈ ⋃₀ G.margSys.faces ↔ {x} ∈ G.margSys := fun x ↦
    Set.mem_sUnion.trans (G.margSys.exists_mem_iff_singleton_mem x)
  let wt : TauCeti.Assignment G.dirGraph.AdjHom ℕ :=
    fun {a b} _ ↦ if {a} ∈ G.selSys ∧ {b} ∈ G.margSys then 0 else 1
  have hwt_pos : ∀ {a b : V} (e : G.dirGraph.AdjHom a b),
      0 < wt e ↔ ¬ ({a} ∈ G.selSys ∧ {b} ∈ G.margSys) := by
    intro a b e; dsimp only [wt]; split_ifs with h <;> simp [h]
  have hrel : (fun a b : V ↦ ∃ e : G.dirGraph.AdjHom a b, 0 < wt e) = G.IsOrdinaryEdge := by
    ext a b; simp only [hwt_pos, SmDG.isOrdinaryEdge_iff]
    exact ⟨fun ⟨e, h⟩ ↦ ⟨e.down, h⟩, fun ⟨hab, h⟩ ↦ ⟨⟨hab⟩, h⟩⟩
  rw [G.isLiftable_iff_ordinaryDigraph_isAcyclic, Digraph.isAcyclic_iff]
  change (∀ v : V, ¬ Relation.TransGen G.IsOrdinaryEdge v v) ↔ _
  rw [← hrel, ← TauCeti.Assignment.isAcyclic_iff_forall_not_transGen,
    TauCeti.Assignment.isAcyclic_def]
  refine ⟨fun h v c hc ↦ ?_, fun h v c hc hall ↦ ?_⟩
  · have hnot := h c hc; push Not at hnot
    obtain ⟨e, he, hle⟩ := hnot
    have hnpos : ¬ 0 < wt e.2.2 := not_lt.mpr hle
    rw [hwt_pos e.2.2, not_not] at hnpos
    exact ⟨e, he, (hsU e.1).mpr hnpos.1, (hmU e.2.1).mpr hnpos.2⟩
  · obtain ⟨e, he, ha, hb⟩ := h v c hc
    exact ((hwt_pos e.2.2).mp (hall e he)) ⟨(hsU e.1).mp ha, (hmU e.2.1).mp hb⟩

/-! ### Proposition 6: Counterexample on `figObsOrDo1` and sharp left-inverse theorem -/

/-- Canonical DAG on `V = Unit` with one marginalized vertex `m`, one selected vertex `s`, and
edges `m → v`, `v → s`, and `m → s`. -/
@[expose] def figObsOrDo1 : CausalDAG Unit where
  M := Unit
  S := Unit
  graph := { Adj := fun u w ↦ match u, w with
    | .marg (), .vis () | .vis (), .sel () | .marg (), .sel () => True | _, _ => False }
  acyclic := isAcyclic_of_source_marg_sink_sel (fun u _ ↦ by cases u <;> exact id)
    (fun _ w ↦ by cases w <;> exact id) Digraph.isAcyclic_bot (fun _ _ h ↦ h)

/-- Canonical DAG on `V = Unit` with one marginalized vertex `m`, one selected vertex `s`, and
edges `m → v` and `v → s`. -/
@[expose] def figObsOrDo2 : CausalDAG Unit where
  M := Unit
  S := Unit
  graph := { Adj := fun u w ↦ match u, w with
    | .marg (), .vis () | .vis (), .sel () => True | _, _ => False }
  acyclic := isAcyclic_of_source_marg_sink_sel (fun u _ ↦ by cases u <;> exact id)
    (fun _ w ↦ by cases w <;> exact id) Digraph.isAcyclic_bot (fun _ _ h ↦ h)

/-- Uniqueness of the single marginalized vertex of `figObsOrDo1`. -/
instance instUniqueFigObsOrDo1M : Unique figObsOrDo1.M := inferInstanceAs (Unique Unit)

/-- Uniqueness of the single selected vertex of `figObsOrDo1`. -/
instance instUniqueFigObsOrDo1S : Unique figObsOrDo1.S := inferInstanceAs (Unique Unit)

/-- Uniqueness of the single marginalized vertex of `figObsOrDo2`. -/
instance instUniqueFigObsOrDo2M : Unique figObsOrDo2.M := inferInstanceAs (Unique Unit)

/-- Uniqueness of the single selected vertex of `figObsOrDo2`. -/
instance instUniqueFigObsOrDo2S : Unique figObsOrDo2.S := inferInstanceAs (Unique Unit)

private lemma maximal_singleton_range {α β : Type u} [PartialOrder β] [Unique α] (f : α → β) :
    Maximal (fun b ↦ ∃ x : α, f x = b) (f default) :=
  ⟨⟨default, rfl⟩, fun _ ⟨x, hx⟩ _ ↦ by rw [← hx, Subsingleton.elim x default]⟩

/-- `figObsOrDo1` is a canonical DAG (`IsCanonicalDAG figObsOrDo1`). -/
theorem isCanonicalDAG_figObsOrDo1 : IsCanonicalDAG figObsOrDo1 := by
  rw [isCanonicalDAG_def]
  let D₄ := mergeS (mergeM (exog (term figObsOrDo1)))
  let m₄ : D₄.M := Quot.mk _ (); let s₄ : D₄.S := Quot.mk _ ()
  have hM₄ : ∀ m : D₄.M, m = m₄ := Quot.ind fun ⟨⟩ ↦ rfl
  have hS₄ : ∀ s : D₄.S, s = s₄ := Quot.ind fun ⟨⟩ ↦ rfl
  have hadj_mv₄ : D₄.graph.Adj (.marg m₄) (.vis ()) := ⟨(), rfl, nofun, Or.inl ⟨trivial, nofun⟩⟩
  have hadj_vs₄ : D₄.graph.Adj (.vis ()) (.sel s₄) := ⟨(), rfl, nofun, Or.inl ⟨trivial, nofun⟩⟩
  have hadj_ms₄ : D₄.graph.Adj (.marg m₄) (.sel s₄) :=
    ⟨(), rfl, (), rfl, nofun, Or.inl ⟨trivial, nofun⟩⟩
  have hsp₄ : D₄.toCausalGraph.IsSpecialPair m₄ s₄ := ⟨hadj_ms₄,
    ⟨(), CausalGraph.mem_visParentsSel_iff.mpr hadj_vs₄, fun ⟨⟩ _ ↦ rfl⟩,
    ⟨(), CausalGraph.mem_visChildrenMarg_iff.mpr hadj_mv₄, fun ⟨⟩ _ ↦ rfl⟩⟩
  let D₅ := splitMtoS D₄
  have hEmptyT : IsEmpty D₄.toCausalGraph.SplitTriple :=
    ⟨fun ⟨⟨⟨m, s⟩, _, hnot⟩, _⟩ ↦ hnot (hM₄ m ▸ hS₄ s ▸ hsp₄)⟩
  let D₆ := toSpecial D₅
  have hEmptyE : IsEmpty D₅.toCausalGraph.ConvEdge :=
    ⟨fun ⟨⟨⟨⟩, ⟨⟩⟩, h⟩ ↦ h.1.2.elim (fun hd ↦ hd.1) (fun ⟨_, _, h1, _, _⟩ ↦ h1.1)⟩
  let m₆ : D₆.M := .inl (.inl m₄); let s₆ : D₆.S := .inl (.inl s₄)
  have hM₆ : ∀ m : D₆.M, m = m₆ := fun
    | .inl (.inl m) => congrArg (Sum.inl ∘ Sum.inl) (hM₄ m)
    | .inl (.inr t) => hEmptyT.elim t | .inr e => hEmptyE.elim e
  have hS₆ : ∀ s : D₆.S, s = s₆ := fun
    | .inl (.inl s) => congrArg (Sum.inl ∘ Sum.inl) (hS₄ s)
    | .inl (.inr t) => hEmptyT.elim t | .inr e => hEmptyE.elim e
  let _ : Unique D₆.M := ⟨⟨m₆⟩, hM₆⟩
  let D₇ := rmvRedM D₆
  let m₇ : D₇.M := ⟨m₆, ⟨⟨_, maximal_singleton_range (fun m : D₆.M ↦ D₆.children (.marg m))⟩,
    hM₆ _⟩⟩
  let s₇ : D₇.S := ⟨s₆, trivial⟩
  have hM₇ : ∀ m : D₇.M, m = m₇ := fun m ↦ Subtype.ext (hM₆ m.1)
  have hS₇ : ∀ s : D₇.S, s = s₇ := fun s ↦ Subtype.ext (hS₆ s.1)
  let _ : Unique D₇.S := ⟨⟨s₇⟩, hS₇⟩
  let P₇ : D₇.toCausalGraph.MaxSelParentSet :=
    ⟨_, maximal_singleton_range (fun s : D₇.S ↦ D₇.parents (.sel s))⟩
  refine ⟨{
    equivM := { toFun := fun _ ↦ ⟨m₇, trivial⟩, invFun := fun _ ↦ (),
                left_inv := fun ⟨⟩ ↦ rfl, right_inv := fun m ↦ (Subtype.ext (hM₇ m.1)).symm }
    equivS := { toFun := fun _ ↦ ⟨s₇, ⟨P₇, hS₇ _⟩⟩, invFun := fun _ ↦ (),
                left_inv := fun ⟨⟩ ↦ rfl, right_inv := fun s ↦ (Subtype.ext (hS₇ s.1)).symm }
    adj_iff := fun u w ↦ by
      rcases u with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases w with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> try exact Iff.rfl
      · exact ⟨fun h ↦ h.1.2.elim (fun hd ↦ hd.1) (fun ⟨_, _, h1, _, _⟩ ↦ h1.1), False.elim⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hadj_vs₄⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hadj_mv₄⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hsp₄⟩ }⟩

/-- `figObsOrDo1` is a canonical DAG whose inverse selected-latent projection
`(slp figObsOrDo1).canGraph` is not isomorphic (fixing visible vertices) to `figObsOrDo1`. -/
theorem prop6_counterexample_figObsOrDo1 :
    IsCanonicalDAG figObsOrDo1 ∧
      IsEmpty (figObsOrDo1.toCausalGraph.NonVisIso (slp figObsOrDo1).canGraph) := by
  refine ⟨isCanonicalDAG_figObsOrDo1, ⟨fun e ↦ ?_⟩⟩
  have hslp := slp_eq_slpOfGraph_of_isCanonicalDAG isCanonicalDAG_figObsOrDo1
  let G₀ := slp figObsOrDo1
  have hmemM : (Set.univ : Set Unit) ∈ (slpOfGraph figObsOrDo1.toCausalGraph).margSys :=
    IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨figObsOrDo1.visChildrenMarg (),
      ⟨(), rfl⟩, fun ⟨⟩ _ ↦ CausalGraph.mem_visChildrenMarg_iff.mpr trivial⟩)
  have hmemS : ({()} : Set Unit) ∈ (slpOfGraph figObsOrDo1.toCausalGraph).selSys :=
    IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨figObsOrDo1.visParentsSel (),
      ⟨(), rfl⟩, fun ⟨⟩ _ ↦ CausalGraph.mem_visParentsSel_iff.mpr trivial⟩)
  have hsp : G₀.IsSpecialEdge () () := by
    change (slp figObsOrDo1).IsSpecialEdge () (); rw [hslp, SmDG.isSpecialEdge_iff]
    exact ⟨Or.inr ⟨(), (), trivial, trivial, trivial⟩, hmemS,
      (slpOfGraph figObsOrDo1.toCausalGraph).margSys.subset_mem hmemM (Set.subset_univ _)⟩
  have hface : (Set.univ : Set Unit) ∈ G₀.margSys.nonemptyMaxFaces := by
    change (Set.univ : Set Unit) ∈ (slp figObsOrDo1).margSys.nonemptyMaxFaces
    rw [hslp, IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
    exact ⟨⟨hmemM, fun _ _ _ ↦ Set.subset_univ _⟩, ⟨(), trivial⟩⟩
  let m₁ : G₀.canGraph.M := .inl ⟨((), ()), hsp⟩
  let m₂ : G₀.canGraph.M := .inr ⟨Set.univ, hface⟩
  exact (nofun : m₁ ≠ m₂) (e.equivM.symm.injective (Subsingleton.elim _ _))

private lemma exists_choose_eq_iff_maximal {I X : Type u} [PartialOrder X] (f : I → X)
    (hinj : Function.Injective f) (i : I) :
    (∃ C : {A : X | Maximal (fun B ↦ ∃ j : I, f j = B) A},
      Classical.choose (Set.mem_ofPred.mp C.2).prop = i) ↔
      Maximal (fun B ↦ ∃ j : I, f j = B) (f i) := by
  refine ⟨fun ⟨C, hi⟩ ↦ ?_, fun hmax ↦ ⟨⟨f i, hmax⟩, hinj (Classical.choose_spec hmax.prop)⟩⟩
  have hspec := Classical.choose_spec (Set.mem_ofPred.mp C.2).prop; rw [hi] at hspec
  exact hspec ▸ C.2

private lemma eq_singleton_of_existsUnique {V : Type u} {S : Set V} (h : ∃! x : V, x ∈ S) :
    S = {h.choose} :=
  Set.ext fun y ↦ ⟨fun hy ↦ Set.mem_singleton_iff.mpr (h.choose_spec.2 y hy),
    fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ h.choose_spec.1⟩

private lemma keep_sum_direct {V E U : Type u} {sys : IndependenceSystem V}
    (F : E ⊕ {A : Set V // A ∈ sys.nonemptyMaxFaces} → Set U)
    (visInj : V ↪ U) (specInj : E ↪ U) (hdisj : ∀ v e, visInj v ≠ specInj e) (ep : E → V)
    (hL : ∀ e u, u ∈ F (.inl e) ↔ u = visInj (ep e) ∨ u = specInj e)
    (hR : ∀ A u, u ∈ F (.inr A) ↔ ∃ v ∈ A.1, u = visInj v)
    (x : E ⊕ {A : Set V // A ∈ sys.nonemptyMaxFaces}) :
    (Function.Injective F) ∧ (Maximal (fun B ↦ ∃ j, F j = B) (F x) ↔
      match x with | .inl _ => True | .inr A => ¬ ∃ e : E, A.1 = {ep e}) := by
  have hinj : Function.Injective F := by
    rintro (e₁ | A₁) (e₂ | A₂) h
    · have hs := (Set.ext_iff.mp h (specInj e₁)).mp ((hL e₁ _).mpr (Or.inr rfl))
      exact ((hL e₂ _).mp hs).elim (fun hv ↦ (hdisj _ _ hv.symm).elim)
        (fun hs' ↦ congrArg Sum.inl (specInj.injective hs'))
    · obtain ⟨v, _, hv⟩ := (hR A₂ _).mp ((Set.ext_iff.mp h _).mp ((hL e₁ _).mpr (Or.inr rfl)))
      exact (hdisj v e₁ hv.symm).elim
    · obtain ⟨v, _, hv⟩ := (hR A₁ _).mp ((Set.ext_iff.mp h _).mpr ((hL e₂ _).mpr (Or.inr rfl)))
      exact (hdisj v e₂ hv.symm).elim
    · refine congrArg Sum.inr (Subtype.ext (Set.ext fun v ↦ ?_))
      have hv := (hR A₁ (visInj v)).symm.trans ((Set.ext_iff.mp h _).trans (hR A₂ (visInj v)))
      exact ⟨fun h1 ↦ let ⟨_, hw, heq⟩ := hv.mp ⟨v, h1, rfl⟩; visInj.injective heq ▸ hw,
        fun h2 ↦ let ⟨_, hw, heq⟩ := hv.mpr ⟨v, h2, rfl⟩; visInj.injective heq ▸ hw⟩
  refine ⟨hinj, ?_⟩
  rcases x with e | A
  · refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨.inl e, rfl⟩, fun B ⟨j, hj⟩ hsub ↦ ?_⟩⟩
    subst hj; have hs := hsub ((hL e _).mpr (Or.inr rfl))
    rcases j with e' | A'
    · exact ((hL e' _).mp hs).elim (fun hv ↦ (hdisj _ _ hv.symm).elim)
        (fun hs' ↦ by rw [specInj.injective hs'])
    · obtain ⟨v, _, hv⟩ := (hR A' _).mp hs; exact (hdisj v e hv.symm).elim
  · refine ⟨fun hmax ⟨e, hAe⟩ ↦ ?_, fun hnot ↦ ⟨⟨.inr A, rfl⟩, fun B ⟨j, hj⟩ hsub ↦ ?_⟩⟩
    · have hsub : F (.inr A) ⊆ F (.inl e) := fun u hu ↦
        let ⟨v, hv, hu'⟩ := (hR A u).mp hu
        hu' ▸ (hL e _).mpr (Or.inl (congrArg visInj (Set.mem_singleton_iff.mp (hAe ▸ hv))))
      obtain ⟨v, _, hv⟩ := (hR A _).mp (hmax.2 ⟨.inl e, rfl⟩ hsub ((hL e _).mpr (Or.inr rfl)))
      exact hdisj v e hv.symm
    · subst hj; rcases j with e | A'
      · exfalso; refine hnot ⟨e, Set.Subset.antisymm (fun v hv ↦ ?_) ?_⟩
        · exact ((hL e _).mp (hsub ((hR A _).mpr ⟨v, hv, rfl⟩))).elim
            (fun hv' ↦ Set.mem_singleton_iff.mpr (visInj.injective hv'))
            (fun hs' ↦ (hdisj v e hs').elim)
        · obtain ⟨v₀, hv₀⟩ := (nonemptyMaxFaces_mem_and_max A.2).2
          exact ((hL e _).mp (hsub ((hR A _).mpr ⟨v₀, hv₀, rfl⟩))).elim
            (fun hv' ↦ Set.singleton_subset_iff.mpr ((visInj.injective hv') ▸ hv₀))
            (fun hs' ↦ (hdisj v₀ e hs').elim)
      · have hAA' : A.1 ⊆ A'.1 := fun v hv ↦
          let ⟨_, hw, heq⟩ := (hR A' _).mp (hsub ((hR A _).mpr ⟨v, hv, rfl⟩))
          (visInj.injective heq) ▸ hw
        have hAmax := (nonemptyMaxFaces_mem_and_max A.2).1
        have hA'mem := (nonemptyMaxFaces_mem_and_max A'.2).1.prop
        rw [show A' = A from Subtype.ext (Set.Subset.antisymm (hAmax.2 hA'mem hAA') hAA')]

private lemma canDAG_keep_iff {V : Type u} [Fintype V] (G : SmDG V) (hLift : G.IsLiftable) :
    (∀ m' : (G.canDAG hLift).M,
      (∃ C : (G.canDAG hLift).toCausalGraph.MaxMargChildSet,
        Classical.choose (Set.mem_ofPred.mp C.2).prop = m') ↔
        match m' with | .inl _ => True | .inr A => ¬ ∃ e : G.SpecialEdgeType, A.1 = {e.1.2}) ∧
    (∀ s₁ : (rmvRedM (G.canDAG hLift)).S,
      (∃ P : (rmvRedM (G.canDAG hLift)).toCausalGraph.MaxSelParentSet,
        Classical.choose (Set.mem_ofPred.mp P.2).prop = s₁) ↔
        match s₁.1 with
        | .inl _ => True
        | .inr B => ¬ ∃ e : G.SpecialEdgeType, B.1 = {e.1.1}) := by
  have hM0 := keep_sum_direct (fun m' : (G.canDAG hLift).M ↦ (G.canDAG hLift).children (.marg m'))
    ⟨CausalVertex.vis, fun _ _ h ↦ CausalVertex.vis.inj h⟩
    ⟨fun e ↦ .sel (.inl e), fun _ _ h ↦ Sum.inl.inj (CausalVertex.sel.inj h)⟩
    (fun _ _ ↦ nofun) (fun e ↦ e.1.2)
    (fun e u ↦ by
      rw [CausalGraph.mem_children_iff]
      rcases u with v | _ | (e' | _) <;> try exact ⟨False.elim, fun h ↦ h.elim nofun nofun⟩
      · exact ⟨fun h ↦ Or.inl (congrArg CausalVertex.vis h),
          fun h ↦ h.elim CausalVertex.vis.inj nofun⟩
      · exact ⟨fun h ↦ Or.inr (congrArg (CausalVertex.sel ∘ Sum.inl) h.symm),
          fun h ↦ h.elim nofun (fun hs ↦ (Sum.inl.inj (CausalVertex.sel.inj hs)).symm)⟩)
    (fun A u ↦ by
      rw [CausalGraph.mem_children_iff]
      rcases u with v | _ | _ <;> try exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ nomatch h⟩
      exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨_, hw, heq⟩ ↦ (CausalVertex.vis.inj heq) ▸ hw⟩)
  have hKeepM : ∀ m' : (G.canDAG hLift).M,
      (∃ C : (G.canDAG hLift).toCausalGraph.MaxMargChildSet,
        Classical.choose (Set.mem_ofPred.mp C.2).prop = m') ↔
        match m' with | .inl _ => True | .inr A => ¬ ∃ e : G.SpecialEdgeType, A.1 = {e.1.2} := by
    intro m'
    have hm1 := exists_choose_eq_iff_maximal _ (hM0 m').1 m'
    rcases m' with e | A <;> exact hm1.trans (hM0 _).2
  have hInlM : ∀ e : G.SpecialEdgeType, _ := fun e ↦ (hKeepM (.inl e)).mpr trivial
  have hS0 := keep_sum_direct
    (fun s : (G.canDAG hLift).S ↦ (rmvRedM (G.canDAG hLift)).parents (.sel ⟨s, trivial⟩))
    ⟨CausalVertex.vis, fun _ _ h ↦ CausalVertex.vis.inj h⟩
    ⟨fun e ↦ .marg ⟨.inl e, hInlM e⟩,
      fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val (CausalVertex.marg.inj h))⟩
    (fun _ _ ↦ nofun) (fun e ↦ e.1.1)
    (fun e u ↦ by
      rw [CausalGraph.mem_parents_iff]
      rcases u with v | ⟨e' | _, _⟩ | _ <;> try exact ⟨False.elim, fun h ↦ h.elim nofun nofun⟩
      · exact ⟨fun h ↦ Or.inl (congrArg CausalVertex.vis h),
          fun h ↦ h.elim CausalVertex.vis.inj nofun⟩
      · exact ⟨fun h ↦ Or.inr (congrArg CausalVertex.marg (Subtype.ext (congrArg Sum.inl h))),
          fun h ↦ h.elim nofun
            (fun hm ↦ Sum.inl.inj (congrArg Subtype.val (CausalVertex.marg.inj hm)))⟩)
    (fun B u ↦ by
      rw [CausalGraph.mem_parents_iff]
      rcases u with v | ⟨_ | _, _⟩ | _ <;> try exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ nomatch h⟩
      exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨_, hw, heq⟩ ↦ (CausalVertex.vis.inj heq) ▸ hw⟩)
  refine ⟨hKeepM, fun s₁ ↦ ?_⟩
  have hInjS : Function.Injective
      (fun j : (rmvRedM (G.canDAG hLift)).S ↦ (rmvRedM (G.canDAG hLift)).parents (.sel j)) :=
    fun ⟨a, _⟩ ⟨b, _⟩ h ↦ Subtype.ext ((hS0 a).1 h)
  have hMaxEq :
      Maximal (fun B ↦ ∃ j : (rmvRedM (G.canDAG hLift)).S,
          (rmvRedM (G.canDAG hLift)).parents (.sel j) = B)
        ((rmvRedM (G.canDAG hLift)).parents (.sel s₁)) =
      Maximal (fun B ↦ ∃ j : (G.canDAG hLift).S,
          (rmvRedM (G.canDAG hLift)).parents (.sel ⟨j, trivial⟩) = B)
        ((rmvRedM (G.canDAG hLift)).parents (.sel ⟨s₁.1, trivial⟩)) :=
    congrArg₂ Maximal
      (funext fun B ↦ propext ⟨fun ⟨⟨j, _⟩, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨⟨j, trivial⟩, h⟩⟩)
      (congrArg (fun x ↦ (rmvRedM (G.canDAG hLift)).parents (.sel x)) (Subtype.ext rfl)).symm
  have hs1 := (exists_choose_eq_iff_maximal _ hInjS s₁).trans hMaxEq.to_iff
  rcases s₁ with ⟨e | B, _⟩ <;> exact hs1.trans (hS0 _).2

private lemma singleton_mem_ofGenerator_range_iff {V I : Type u} (g : I → Set V) (v : V) :
    {v} ∈ IndependenceSystem.ofGenerator (Set.range g) ↔ ∃ i : I, v ∈ g i := by
  rw [IndependenceSystem.mem_ofGenerator_iff]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ Or.inr ⟨g i, ⟨i, rfl⟩, Set.singleton_subset_iff.mpr hi⟩⟩
  rintro (h0 | ⟨_, ⟨i, rfl⟩, hv⟩)
  · exact absurd (Set.mem_singleton v) (h0 ▸ Set.notMem_empty v)
  · exact ⟨i, hv (Set.mem_singleton v)⟩

private lemma pure_face_mem_and_not_cov {V I J E : Type u} (g : I → Set V) (R : I → J → Prop)
    (ep : E → V) (hSubEq : ∀ {i₁ i₂ : I}, (∀ j, ¬ R i₁ j) → g i₁ ⊆ g i₂ → i₁ = i₂)
    (hNe : ∀ {i : I}, (∀ j, ¬ R i j) → (g i).Nonempty)
    (hCov : ∀ e : E, ∃ i j, R i j ∧ g i = {ep e}) {i : I} (hno : ∀ j, ¬ R i j) :
    g i ∈ (IndependenceSystem.ofGenerator (Set.range g)).nonemptyMaxFaces ∧
      ¬ ∃ e : E, g i = {ep e} := by
  have hmem : g i ∈ IndependenceSystem.ofGenerator (Set.range g) :=
    IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨_, ⟨i, rfl⟩, Set.Subset.rfl⟩)
  refine ⟨IndependenceSystem.mem_nonemptyMaxFaces_iff.mpr
    ⟨IndependenceSystem.mem_maximalFaces_iff.mpr ⟨hmem, fun B hB hsub ↦ ?_⟩, hNe hno⟩,
    fun ⟨e, he⟩ ↦ ?_⟩
  · rcases IndependenceSystem.mem_ofGenerator_iff.mp hB with rfl | ⟨_, ⟨i', rfl⟩, hBi'⟩
    · exact (Set.not_nonempty_empty ((hNe hno).mono hsub)).elim
    · exact (hSubEq hno (hsub.trans hBi')) ▸ hBi'
  · obtain ⟨i', j', hij', hi'⟩ := hCov e
    exact hno j' ((hSubEq hno (he.trans hi'.symm).le) ▸ hij')

private lemma range_toCan_iff {V I J E : Type u} {sys : IndependenceSystem V} {g : I → Set V}
    (hsys : sys = IndependenceSystem.ofGenerator (Set.range g)) {R : I → J → Prop} {ep : E → V}
    {toCan : I → E ⊕ {A : Set V // A ∈ sys.nonemptyMaxFaces}}
    (hPos : ∀ {i j}, R i j → ∃ e, toCan i = .inl e ∧ g i = {ep e})
    (hNeg : ∀ {i}, (∀ j, ¬ R i j) → ∀ hA, toCan i = .inr ⟨g i, hA⟩)
    (hPure : ∀ {i}, (∀ j, ¬ R i j) → g i ∈ sys.nonemptyMaxFaces ∧ ¬ ∃ e, g i = {ep e})
    (hInl : ∀ e : E, ∃ i : I, toCan i = .inl e)
    (x : E ⊕ {A : Set V // A ∈ sys.nonemptyMaxFaces}) :
    (match x with | .inl _ => True | .inr A => ¬ ∃ e : E, A.1 = {ep e}) ↔ ∃ i : I, toCan i = x := by
  rcases x with e | A
  · exact ⟨fun _ ↦ hInl e, fun _ ↦ trivial⟩
  · refine ⟨fun hnot ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · obtain ⟨hAmax, hAne⟩ := nonemptyMaxFaces_mem_and_max A.2
      have hAmem : A.1 ∈ IndependenceSystem.ofGenerator (Set.range g) := hsys ▸ hAmax.prop
      rcases IndependenceSystem.mem_ofGenerator_iff.mp hAmem with h0 | ⟨_, ⟨i, rfl⟩, hAi⟩
      · exact (Set.not_nonempty_empty (h0 ▸ hAne)).elim
      · have hgi : g i ∈ sys := hsys.symm ▸
          IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨_, ⟨i, rfl⟩, Set.Subset.rfl⟩)
        have hiA : g i = A.1 := Set.Subset.antisymm (hAmax.2 hgi hAi) hAi
        have hno : ∀ j, ¬ R i j := fun j hij ↦
          let ⟨e, _, hge⟩ := hPos hij; hnot ⟨e, hiA.symm.trans hge⟩
        exact ⟨i, (hNeg hno (hPure hno).1).trans (congrArg Sum.inr (Subtype.ext hiA))⟩
    · by_cases hR : ∃ j, R i j
      · obtain ⟨j, hij⟩ := hR; obtain ⟨_, htc, _⟩ := hPos hij; rw [htc] at hi; exact nomatch hi
      · have hno : ∀ j, ¬ R i j := fun j hij ↦ hR ⟨j, hij⟩
        rw [hNeg hno (hPure hno).1] at hi; exact (Sum.inr.inj hi).symm ▸ (hPure hno).2

/-- For any `D` satisfying `IsToSpecial`, `IsIrredundant`, no isolated non-visible vertices, and no
duplicate special edges, `slpOfGraph D.toCausalGraph` is liftable and `D` is isomorphic (fixing
visible vertices) to `rmvRedS (rmvRedM ((slpOfGraph D.toCausalGraph).canDAG _))`. -/
theorem canDAG_slp_rmvRed_nonVisIso {V : Type u} [Fintype V] (D : CausalDAG V)
    (hToSpec : D.toCausalGraph.IsToSpecial) (hIrred : D.toCausalGraph.IsIrredundant)
    (hNoIso : (∀ m : D.M, (D.children (.marg m)).Nonempty) ∧
      (∀ s : D.S, (D.parents (.sel s)).Nonempty))
    (hNoDup : ∀ m₁ s₁ m₂ s₂, D.graph.Adj (.marg m₁) (.sel s₁) →
      D.graph.Adj (.marg m₂) (.sel s₂) → D.visParentsSel s₁ = D.visParentsSel s₂ →
      D.visChildrenMarg m₁ = D.visChildrenMarg m₂ → m₁ = m₂ ∧ s₁ = s₂) :
    ∃ hLift : (slpOfGraph D.toCausalGraph).IsLiftable,
      Nonempty (D.toCausalGraph.NonVisIso
        (rmvRedS (rmvRedM ((slpOfGraph D.toCausalGraph).canDAG hLift))).toCausalGraph) := by
  classical
  obtain ⟨⟨⟨hExog, hMergeM, hMergeS⟩, hSplit⟩, hNoConv⟩ := hToSpec
  obtain ⟨hNoInM, hNoOutS⟩ := CausalGraph.isExogTerm_def D.toCausalGraph ▸ hExog
  obtain ⟨hIrrM, hIrrS⟩ := hIrred
  let G := slpOfGraph D.toCausalGraph
  have hMemMarg : ∀ {v : V}, {v} ∈ G.margSys ↔ ∃ m : D.M, D.graph.Adj (.marg m) (.vis v) :=
    fun {v} ↦ (singleton_mem_ofGenerator_range_iff D.visChildrenMarg v).trans
      (exists_congr fun _ ↦ CausalGraph.mem_visChildrenMarg_iff)
  have hMemSel : ∀ {v : V}, {v} ∈ G.selSys ↔ ∃ s : D.S, D.graph.Adj (.vis v) (.sel s) :=
    fun {v} ↦ (singleton_mem_ofGenerator_range_iff D.visParentsSel v).trans
      (exists_congr fun _ ↦ CausalGraph.mem_visParentsSel_iff)
  have hOrdEq : ∀ a b : V, G.IsOrdinaryEdge a b ↔ D.graph.Adj (.vis a) (.vis b) := fun a b ↦ by
    rw [SmDG.isOrdinaryEdge_iff]
    exact ⟨fun ⟨hab, hnot⟩ ↦ hab.elim id fun ⟨m, s, has, _, hmb⟩ ↦
        (hnot ⟨hMemSel.mpr ⟨s, has⟩, hMemMarg.mpr ⟨m, hmb⟩⟩).elim,
      fun hadj ↦ ⟨Or.inl hadj, fun ⟨ha, hb⟩ ↦ hNoConv a b ⟨hadj, hMemSel.mp ha, hMemMarg.mp hb⟩⟩⟩
  have hLift : G.IsLiftable := G.isLiftable_iff_ordinaryDigraph_isAcyclic.mpr
    (D.visDigraph_isAcyclic.anti fun a b h ↦ (hOrdEq a b).mp h)
  refine ⟨hLift, ?_⟩
  have hSpecIff : ∀ a b : V, G.IsSpecialEdge a b ↔
      ∃ m s, D.graph.Adj (.marg m) (.sel s) ∧
        D.visParentsSel s = {a} ∧ D.visChildrenMarg m = {b} := fun a b ↦ by
    rw [SmDG.isSpecialEdge_iff]
    refine ⟨fun ⟨hab, ha, hb⟩ ↦ ?_, fun ⟨m, s, hms, hsa, hmb⟩ ↦ ?_⟩
    · rcases hab with hadj | ⟨m, s, has, hms, hmb⟩
      · exact ((G.isOrdinaryEdge_iff.mp ((hOrdEq a b).mpr hadj)).2 ⟨ha, hb⟩).elim
      · obtain ⟨_, huS, huM⟩ := hSplit m s hms
        have haEq := huS.choose_spec.2 a (CausalGraph.mem_visParentsSel_iff.mpr has)
        have hbEq := huM.choose_spec.2 b (CausalGraph.mem_visChildrenMarg_iff.mpr hmb)
        exact ⟨m, s, hms,
          (eq_singleton_of_existsUnique huS).trans (congrArg singleton haEq).symm,
          (eq_singleton_of_existsUnique huM).trans (congrArg singleton hbEq).symm⟩
    · have has := CausalGraph.mem_visParentsSel_iff.mp (hsa ▸ Set.mem_singleton a)
      have hmb' := CausalGraph.mem_visChildrenMarg_iff.mp (hmb ▸ Set.mem_singleton b)
      exact ⟨Or.inr ⟨m, s, has, hms, hmb'⟩, hMemSel.mpr ⟨s, has⟩, hMemMarg.mpr ⟨m, hmb'⟩⟩
  have hSubM : ∀ {m₁ m₂ : D.M}, (∀ s, ¬ D.graph.Adj (.marg m₁) (.sel s)) →
      D.visChildrenMarg m₁ ⊆ D.visChildrenMarg m₂ → m₁ = m₂ := fun hno hsub ↦
    hIrrM _ _ fun w hw ↦ by
      rw [CausalGraph.mem_children_iff] at hw ⊢
      rcases w with v | m' | s
      · exact CausalGraph.mem_visChildrenMarg_iff.mp
          (hsub (CausalGraph.mem_visChildrenMarg_iff.mpr hw))
      · exact (hNoInM _ m' hw).elim
      · exact (hno s hw).elim
  have hSubS : ∀ {s₁ s₂ : D.S}, (∀ m, ¬ D.graph.Adj (.marg m) (.sel s₁)) →
      D.visParentsSel s₁ ⊆ D.visParentsSel s₂ → s₁ = s₂ := fun hno hsub ↦
    hIrrS _ _ fun u hu ↦ by
      rw [CausalGraph.mem_parents_iff] at hu ⊢
      rcases u with v | m | s'
      · exact CausalGraph.mem_visParentsSel_iff.mp
          (hsub (CausalGraph.mem_visParentsSel_iff.mpr hu))
      · exact (hno m hu).elim
      · exact (hNoOutS s' _ hu).elim
  have hPureM : ∀ {m : D.M}, (∀ s, ¬ D.graph.Adj (.marg m) (.sel s)) →
      D.visChildrenMarg m ∈ G.margSys.nonemptyMaxFaces ∧
        ¬ ∃ e : G.SpecialEdgeType, D.visChildrenMarg m = {e.1.2} :=
    pure_face_mem_and_not_cov D.visChildrenMarg (fun m s ↦ D.graph.Adj (.marg m) (.sel s))
      (fun e : G.SpecialEdgeType ↦ e.1.2) hSubM
      (fun {m} hno ↦ by
        obtain ⟨w, hw⟩ := hNoIso.1 m; rw [CausalGraph.mem_children_iff] at hw
        cases w with
        | vis v => exact ⟨v, CausalGraph.mem_visChildrenMarg_iff.mpr hw⟩
        | marg m' => exact (hNoInM _ m' hw).elim | sel s => exact (hno s hw).elim)
      (fun e ↦ let ⟨m, s, hms, _, hmb⟩ := (hSpecIff e.1.1 e.1.2).mp e.2; ⟨m, s, hms, hmb⟩)
  have hPureS : ∀ {s : D.S}, (∀ m, ¬ D.graph.Adj (.marg m) (.sel s)) →
      D.visParentsSel s ∈ G.selSys.nonemptyMaxFaces ∧
        ¬ ∃ e : G.SpecialEdgeType, D.visParentsSel s = {e.1.1} :=
    pure_face_mem_and_not_cov D.visParentsSel (fun s m ↦ D.graph.Adj (.marg m) (.sel s))
      (fun e : G.SpecialEdgeType ↦ e.1.1) hSubS
      (fun {s} hno ↦ by
        obtain ⟨u, hu⟩ := hNoIso.2 s; rw [CausalGraph.mem_parents_iff] at hu
        cases u with
        | vis v => exact ⟨v, CausalGraph.mem_visParentsSel_iff.mpr hu⟩
        | marg m => exact (hno m hu).elim | sel s' => exact (hNoOutS s' _ hu).elim)
      (fun e ↦ let ⟨m, s, hms, hsa, _⟩ := (hSpecIff e.1.1 e.1.2).mp e.2; ⟨s, m, hms, hsa⟩)
  let mkEdge : ∀ (m : D.M) (s : D.S), D.graph.Adj (.marg m) (.sel s) → G.SpecialEdgeType :=
    fun m s hms ↦ ⟨((hSplit m s hms).2.1.choose, (hSplit m s hms).2.2.choose),
      (hSpecIff _ _).mpr ⟨m, s, hms, eq_singleton_of_existsUnique (hSplit m s hms).2.1,
        eq_singleton_of_existsUnique (hSplit m s hms).2.2⟩⟩
  let toCanM : D.M → G.canGraph.M := fun m ↦
    if hm : ∃ s : D.S, D.graph.Adj (.marg m) (.sel s) then .inl (mkEdge m hm.choose hm.choose_spec)
    else .inr ⟨D.visChildrenMarg m, (hPureM fun s hs ↦ hm ⟨s, hs⟩).1⟩
  let toCanS : D.S → G.canGraph.S := fun s ↦
    if hs : ∃ m : D.M, D.graph.Adj (.marg m) (.sel s) then .inl (mkEdge hs.choose s hs.choose_spec)
    else .inr ⟨D.visParentsSel s, (hPureS fun m hm ↦ hs ⟨m, hm⟩).1⟩
  have toCanM_neg : ∀ {m} (hm : ¬ ∃ s, D.graph.Adj (.marg m) (.sel s)),
      toCanM m = .inr ⟨D.visChildrenMarg m, (hPureM fun s hs ↦ hm ⟨s, hs⟩).1⟩ :=
    fun hm ↦ dite_eq_right_of_eq_false (eq_false hm)
  have toCanS_neg : ∀ {s} (hs : ¬ ∃ m, D.graph.Adj (.marg m) (.sel s)),
      toCanS s = .inr ⟨D.visParentsSel s, (hPureS fun m hm ↦ hs ⟨m, hm⟩).1⟩ :=
    fun hs ↦ dite_eq_right_of_eq_false (eq_false hs)
  have hSpecToCan : ∀ {m : D.M} {s : D.S} (hms : D.graph.Adj (.marg m) (.sel s)),
      toCanM m = .inl (mkEdge m s hms) ∧ toCanS s = .inl (mkEdge m s hms) ∧
        D.visParentsSel s = {(mkEdge m s hms).1.1} ∧
        D.visChildrenMarg m = {(mkEdge m s hms).1.2} := by
    intro m s hms
    have eqM : ∀ {m₁ m₂ s₁ s₂} (h₁ : D.graph.Adj (.marg m₁) (.sel s₁))
        (h₂ : D.graph.Adj (.marg m₂) (.sel s₂)), m₁ = m₂ → s₁ = s₂ →
        mkEdge m₁ s₁ h₁ = mkEdge m₂ s₂ h₂ := by rintro _ _ _ _ _ _ rfl rfl; rfl
    have hm : ∃ s', D.graph.Adj (.marg m) (.sel s') := ⟨s, hms⟩
    have hs : ∃ m', D.graph.Adj (.marg m') (.sel s) := ⟨m, hms⟩
    exact ⟨(dite_eq_left_of_eq_true (eq_true hm)).trans
        (congrArg Sum.inl (eqM hm.choose_spec hms rfl (hMergeS _ _ ⟨m, hm.choose_spec, hms⟩))),
      (dite_eq_left_of_eq_true (eq_true hs)).trans
        (congrArg Sum.inl (eqM hs.choose_spec hms (hMergeM _ _ ⟨s, hs.choose_spec, hms⟩) rfl)),
      eq_singleton_of_existsUnique (hSplit m s hms).2.1,
      eq_singleton_of_existsUnique (hSplit m s hms).2.2⟩
  have hInjM : Function.Injective toCanM := fun m₁ m₂ hEq ↦ by
    by_cases hm₁ : ∃ s, D.graph.Adj (.marg m₁) (.sel s) <;>
      by_cases hm₂ : ∃ s, D.graph.Adj (.marg m₂) (.sel s)
    · obtain ⟨s₁, hs₁⟩ := hm₁; obtain ⟨s₂, hs₂⟩ := hm₂
      obtain ⟨h1, _, hp₁, hc₁⟩ := hSpecToCan hs₁; obtain ⟨h2, _, hp₂, hc₂⟩ := hSpecToCan hs₂
      have he := Sum.inl.inj (h1.symm.trans (hEq.trans h2))
      exact (hNoDup m₁ s₁ m₂ s₂ hs₁ hs₂ (hp₁.trans (he ▸ hp₂.symm)) (hc₁.trans (he ▸ hc₂.symm))).1
    · obtain ⟨_, hs₁⟩ := hm₁; rw [(hSpecToCan hs₁).1, toCanM_neg hm₂] at hEq; exact nomatch hEq
    · obtain ⟨_, hs₂⟩ := hm₂; rw [toCanM_neg hm₁, (hSpecToCan hs₂).1] at hEq; exact nomatch hEq
    · rw [toCanM_neg hm₁, toCanM_neg hm₂] at hEq
      exact hSubM (fun s hs ↦ hm₁ ⟨s, hs⟩) (congrArg Subtype.val (Sum.inr.inj hEq)).le
  have hInjS : Function.Injective toCanS := fun s₁ s₂ hEq ↦ by
    by_cases hs₁ : ∃ m, D.graph.Adj (.marg m) (.sel s₁) <;>
      by_cases hs₂ : ∃ m, D.graph.Adj (.marg m) (.sel s₂)
    · obtain ⟨m₁, hm₁⟩ := hs₁; obtain ⟨m₂, hm₂⟩ := hs₂
      obtain ⟨_, h1, hp₁, hc₁⟩ := hSpecToCan hm₁; obtain ⟨_, h2, hp₂, hc₂⟩ := hSpecToCan hm₂
      have he := Sum.inl.inj (h1.symm.trans (hEq.trans h2))
      exact (hNoDup m₁ s₁ m₂ s₂ hm₁ hm₂ (hp₁.trans (he ▸ hp₂.symm)) (hc₁.trans (he ▸ hc₂.symm))).2
    · obtain ⟨_, hm₁⟩ := hs₁; rw [(hSpecToCan hm₁).2.1, toCanS_neg hs₂] at hEq; exact nomatch hEq
    · obtain ⟨_, hm₂⟩ := hs₂; rw [toCanS_neg hs₁, (hSpecToCan hm₂).2.1] at hEq; exact nomatch hEq
    · rw [toCanS_neg hs₁, toCanS_neg hs₂] at hEq
      exact hSubS (fun m hm ↦ hs₁ ⟨m, hm⟩) (congrArg Subtype.val (Sum.inr.inj hEq)).le
  obtain ⟨hKeepM0, hKeepS0⟩ := canDAG_keep_iff G hLift
  let DM := rmvRedM (G.canDAG hLift)
  have hEdgeEq : ∀ {e : G.SpecialEdgeType} {m s} (hms : D.graph.Adj (.marg m) (.sel s)),
      D.visParentsSel s = {e.1.1} → D.visChildrenMarg m = {e.1.2} → mkEdge m s hms = e :=
    fun hms hsa hmb ↦ Subtype.ext (Prod.ext
      (Set.singleton_injective ((hSpecToCan hms).2.2.1.symm.trans hsa))
      (Set.singleton_injective ((hSpecToCan hms).2.2.2.symm.trans hmb)))
  have hKeepM_iff : ∀ m' : (G.canDAG hLift).M,
      (∃ C : (G.canDAG hLift).toCausalGraph.MaxMargChildSet,
        Classical.choose (Set.mem_ofPred.mp C.2).prop = m') ↔ ∃ m : D.M, toCanM m = m' :=
    fun m' ↦ by
    have hr := range_toCan_iff rfl (R := fun m s ↦ D.graph.Adj (.marg m) (.sel s))
      (fun hms ↦ ⟨_, (hSpecToCan hms).1, (hSpecToCan hms).2.2.2⟩)
      (fun hno _ ↦ toCanM_neg fun ⟨s, hs⟩ ↦ hno s hs) hPureM
      (fun e ↦ let ⟨m, s, hms, hsa, hmb⟩ := (hSpecIff e.1.1 e.1.2).mp e.2
        ⟨m, (hSpecToCan hms).1.trans (congrArg Sum.inl (hEdgeEq hms hsa hmb))⟩) m'
    rcases m' with _ | _ <;> exact (hKeepM0 _).trans hr
  have hKeepS_iff : ∀ s₁ : DM.S,
      (∃ P : DM.toCausalGraph.MaxSelParentSet,
        Classical.choose (Set.mem_ofPred.mp P.2).prop = s₁) ↔ ∃ s : D.S, toCanS s = s₁.1 :=
    fun s₁ ↦ by
      have hr := range_toCan_iff rfl (R := fun s m ↦ D.graph.Adj (.marg m) (.sel s))
        (fun hms ↦ ⟨_, (hSpecToCan hms).2.1, (hSpecToCan hms).2.2.1⟩)
        (fun hno _ ↦ toCanS_neg fun ⟨m, hm⟩ ↦ hno m hm) hPureS
        (fun e ↦ let ⟨m, s, hms, hsa, hmb⟩ := (hSpecIff e.1.1 e.1.2).mp e.2
          ⟨s, (hSpecToCan hms).2.1.trans (congrArg Sum.inl (hEdgeEq hms hsa hmb))⟩) s₁.1
      rcases s₁ with ⟨_ | _, _⟩ <;> exact (hKeepS0 _).trans hr
  let DR := rmvRedS DM
  let fM : D.M → DR.M := fun m ↦ ⟨⟨toCanM m, (hKeepM_iff _).mpr ⟨m, rfl⟩⟩, trivial⟩
  let fS : D.S → DR.S := fun s ↦ ⟨⟨toCanS s, trivial⟩, (hKeepS_iff _).mpr ⟨s, rfl⟩⟩
  let eM : D.M ≃ DR.M := Equiv.ofBijective fM
    ⟨fun _ _ h ↦ hInjM (congrArg (fun x : DR.M ↦ x.1.1) h),
     fun ⟨⟨m', hm'⟩, _⟩ ↦
       let ⟨m, hm⟩ := (hKeepM_iff m').mp hm'; ⟨m, Subtype.ext (Subtype.ext hm)⟩⟩
  let eS : D.S ≃ DR.S := Equiv.ofBijective fS
    ⟨fun _ _ h ↦ hInjS (congrArg (fun x : DR.S ↦ x.1.1) h),
     fun ⟨s₁, hs₁⟩ ↦ let ⟨s, hs⟩ := (hKeepS_iff s₁).mp hs₁; ⟨s, Subtype.ext (Subtype.ext hs)⟩⟩
  refine ⟨{ equivM := eM, equivS := eS, adj_iff := fun u w ↦ ?_ }⟩
  have hMap : ∀ x : D.Vertex,
      CausalVertex.mapNonVis Subtype.val Subtype.val
        (CausalVertex.mapNonVis Subtype.val Subtype.val (CausalVertex.mapNonVis eM eS x)) =
        CausalVertex.mapNonVis toCanM toCanS x := fun
    | .vis _ => rfl
    | .marg m =>
      congrArg CausalVertex.marg (congrArg (fun x : DR.M ↦ x.1.1) (Equiv.ofBijective_apply fM _ m))
    | .sel s =>
      congrArg CausalVertex.sel (congrArg (fun x : DR.S ↦ x.1.1) (Equiv.ofBijective_apply fS _ s))
  refine (congrArg₂ G.canGraph.graph.Adj (hMap u) (hMap w)).to_iff.trans ?_
  have hSrc := (CausalGraph.isExogTerm_def G.canGraph ▸ G.canGraph_isToSpecial.1.1.1).1
  have hSink := (CausalGraph.isExogTerm_def G.canGraph ▸ G.canGraph_isToSpecial.1.1.1).2
  rcases u with a | m | s
  · rcases w with b | m | s
    · exact hOrdEq a b
    · exact ⟨fun h ↦ (hSrc _ (toCanM m) h).elim, fun h ↦ (hNoInM _ m h).elim⟩
    · rw [CausalVertex.mapNonVis_vis, CausalVertex.mapNonVis_sel]
      by_cases hs : ∃ m, D.graph.Adj (.marg m) (.sel s)
      · obtain ⟨m, hms⟩ := hs; obtain ⟨_, hS, hsa, _⟩ := hSpecToCan hms; rw [hS]
        change a = (mkEdge m s hms).1.1 ↔ D.graph.Adj (.vis a) (.sel s)
        rw [← Set.mem_singleton_iff, ← hsa, CausalGraph.mem_visParentsSel_iff]
      · rw [toCanS_neg hs]; exact CausalGraph.mem_visParentsSel_iff
  · rcases w with b | m₂ | s
    · rw [CausalVertex.mapNonVis_marg, CausalVertex.mapNonVis_vis]
      by_cases hm : ∃ s, D.graph.Adj (.marg m) (.sel s)
      · obtain ⟨s, hms⟩ := hm; obtain ⟨hM, _, _, hmb⟩ := hSpecToCan hms; rw [hM]
        change b = (mkEdge m s hms).1.2 ↔ D.graph.Adj (.marg m) (.vis b)
        rw [← Set.mem_singleton_iff, ← hmb, CausalGraph.mem_visChildrenMarg_iff]
      · rw [toCanM_neg hm]; exact CausalGraph.mem_visChildrenMarg_iff
    · exact ⟨fun h ↦ (hSrc _ (toCanM m₂) h).elim, fun h ↦ (hNoInM _ m₂ h).elim⟩
    · rw [CausalVertex.mapNonVis_marg, CausalVertex.mapNonVis_sel]
      refine ⟨fun h ↦ ?_, fun hms ↦ ?_⟩
      · by_cases hm : ∃ s', D.graph.Adj (.marg m) (.sel s') <;>
          by_cases hs : ∃ m', D.graph.Adj (.marg m') (.sel s)
        · obtain ⟨s₁, hs₁⟩ := hm; obtain ⟨m₂, hm₂⟩ := hs
          obtain ⟨hM, _, hp₁, hc₁⟩ := hSpecToCan hs₁; obtain ⟨_, hS, hp₂, hc₂⟩ := hSpecToCan hm₂
          rw [hM, hS] at h; have he : mkEdge m s₁ hs₁ = mkEdge m₂ s hm₂ := h
          obtain ⟨_, rfl⟩ := hNoDup m s₁ m₂ s hs₁ hm₂ (hp₁.trans (he ▸ hp₂.symm))
            (hc₁.trans (he ▸ hc₂.symm))
          exact hs₁
        · rw [toCanS_neg hs] at h; revert h; rcases toCanM m with _ | _ <;> exact False.elim
        · rw [toCanM_neg hm] at h; revert h; rcases toCanS s with _ | _ <;> exact False.elim
        · rw [toCanM_neg hm, toCanS_neg hs] at h; exact h.elim
      · rw [(hSpecToCan hms).1, (hSpecToCan hms).2.1]; rfl
  · exact ⟨fun h ↦ (hSink (toCanS s) _ h).elim, fun h ↦ (hNoOutS s _ h).elim⟩

/-- Corollary of `canDAG_slp_rmvRed_nonVisIso`: when no singleton maximal face of
`slpOfGraph D.toCausalGraph` is covered by a special edge, `D.toCausalGraph` is isomorphic to
`(slpOfGraph D.toCausalGraph).canGraph`. -/
theorem canGraph_slp_nonVisIso {V : Type u} [Fintype V] (D : CausalDAG V)
    (hToSpec : D.toCausalGraph.IsToSpecial) (hIrred : D.toCausalGraph.IsIrredundant)
    (hNoIso : (∀ m : D.M, (D.children (.marg m)).Nonempty) ∧
      (∀ s : D.S, (D.parents (.sel s)).Nonempty))
    (hNoDup : ∀ m₁ s₁ m₂ s₂, D.graph.Adj (.marg m₁) (.sel s₁) →
      D.graph.Adj (.marg m₂) (.sel s₂) → D.visParentsSel s₁ = D.visParentsSel s₂ →
      D.visChildrenMarg m₁ = D.visChildrenMarg m₂ → m₁ = m₂ ∧ s₁ = s₂)
    (hNoCov : ∀ e : (slpOfGraph D.toCausalGraph).SpecialEdgeType,
      {e.1.2} ∉ (slpOfGraph D.toCausalGraph).margSys.nonemptyMaxFaces ∧
        {e.1.1} ∉ (slpOfGraph D.toCausalGraph).selSys.nonemptyMaxFaces) :
    Nonempty (D.toCausalGraph.NonVisIso (slpOfGraph D.toCausalGraph).canGraph) := by
  obtain ⟨hLift, ⟨e₀⟩⟩ := canDAG_slp_rmvRed_nonVisIso D hToSpec hIrred hNoIso hNoDup
  obtain ⟨hKeepM0, hKeepS0⟩ := canDAG_keep_iff (slpOfGraph D.toCausalGraph) hLift
  refine ⟨e₀.trans
    { equivM := { toFun := fun x ↦ x.1.1, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
                  invFun := fun m' ↦ ⟨⟨m', (hKeepM0 m').mpr <| match m' with
                    | .inl _ => trivial | .inr A => fun ⟨e, hA⟩ ↦ (hNoCov e).1 (hA ▸ A.2)⟩,
                    trivial⟩ }
      equivS := { toFun := fun x ↦ x.1.1, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
                  invFun := fun s' ↦ ⟨⟨s', trivial⟩, (hKeepS0 ⟨s', trivial⟩).mpr <| match s' with
                    | .inl _ => trivial | .inr B => fun ⟨e, hB⟩ ↦ (hNoCov e).2 (hB ▸ B.2)⟩ }
      adj_iff := fun u w ↦ by cases u <;> cases w <;> exact Iff.rfl }⟩

end Papers.arxiv_2509_20433
