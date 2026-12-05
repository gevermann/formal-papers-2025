module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2503_11907.Defs

/-!
# Maker–Breaker Critical Hypergraphs and MBD Critical Graphs

Theory of Maker–Breaker critical and atomic Maker–Breaker critical hypergraphs together with
structural reductions, connectivity, closed-neighborhood hypergraph criticality transfer, and
atomic-core decomposition for Maker–Breaker domination game critical graphs (`arXiv:2503.11907v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».IsMakerBreakerCritical`,
  `Papers.«arxiv-2503.11907».makerWins_iff_exists_isMakerBreakerCritical_subhypergraph`,
  `Papers.«arxiv-2503.11907».isMakerBreakerCritical_iff_induce_sdiff_of_isIsolated`,
  `Papers.«arxiv-2503.11907».forall_component_eq_singleton_isIsolated_of_isMakerBreakerCritical`,
  `Papers.«arxiv-2503.11907».disconnected_isMakerBreakerCritical_components`: Maker–Breaker
  criticality on hypergraphs, critical subhypergraph extraction, isolated-vertex invariance, and
  component structure.
- `Papers.«arxiv-2503.11907».IsAtomicMakerBreakerCritical`,
  `Papers.«arxiv-2503.11907».makerWins_iff_exists_isAtomicMakerBreakerCritical_subhypergraph`,
  `Papers.«arxiv-2503.11907».IsAtomicMakerBreakerCritical.isConnected`: atomic Maker–Breaker
  critical hypergraphs, atomic critical subhypergraph extraction, and connectedness.
- `IsMBDCritical.isMakerBreakerCritical_closedNeighborHypergraph` and
  `IsAtomicMBDCritical.isAtomicMakerBreakerCritical_closedNeighborHypergraph` (in
  `Papers.«arxiv-2503.11907»`): transfer of (atomic) MBD criticality from `(G, D)` to `𝒩(G, D)`.
- `Papers.«arxiv-2503.11907».closedNeighborHypergraph_deleteEdges_eq`,
  `Papers.«arxiv-2503.11907».isMBDCritical_deleteEdges_singleton_iff`,
  `Papers.«arxiv-2503.11907».isMBDCritical_induce_compl_singleton_iff`,
  `Papers.«arxiv-2503.11907».reachable_of_notMem_of_isMBDCritical`,
  `Papers.«arxiv-2503.11907».disconnected_isMBDCritical_connectedComponents`: invariance of MBD
  criticality under predominated edge deletion and isolated predominated vertex deletion, and
  single-component concentration of `V(G) \ D`.
- `Papers.«arxiv-2503.11907».isAtomicMBDCritical_bot_empty`,
  `Papers.«arxiv-2503.11907».subsingleton_and_eq_empty_of_isAtomicMBDCritical_of_isIsolated`,
  `Papers.«arxiv-2503.11907».IsAtomicMBDCritical.connected`,
  `Papers.«arxiv-2503.11907».atomicCoreVerts`, `Papers.«arxiv-2503.11907».atomicCoreGraph`,
  `Papers.«arxiv-2503.11907».atomicCorePredom`, `Papers.«arxiv-2503.11907».atomicCoreSubgraph`,
  `Papers.«arxiv-2503.11907».isAtomicMBDCritical_atomicCoreGraph`: uniqueness of `(P_1, ∅)` with
  an isolated vertex, connectedness of atomic MBD critical graphs, and reduction of any MBD
  critical graph `(G, D)` to its connected atomic MBD critical core.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - Section 2 (`main.tex:188-221`): Definition 2.1 (`IsMakerBreakerCritical`),
    `\label{prop:critical-hgs-properties}` (`main.tex:196-210`), atomic Maker–Breaker critical
    hypergraphs (`IsAtomicMakerBreakerCritical`), and Corollary 2.3 (`main.tex:214-219`).
  - Section 3 (`main.tex:226-257`): `\label{prop:MBDcritical}` (`main.tex:233-249`) and atomic
    core reduction and `(P_1, ∅)` uniqueness (`main.tex:256`).
  - Section 6.3 (`main.tex:1213`): MBD-critical (resp. atomic MBD-critical) `(G, D)` implies
    Maker–Breaker critical (resp. atomic Maker–Breaker critical) `𝒩(G, D)`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

/-! ### 1. Maker–Breaker Critical and Atomic Maker–Breaker Critical Hypergraphs (Section 2) -/

section CriticalHypergraphs
variable {V W : Type*}

private lemma hypergraph_isIsolated_iff {H : Hypergraph V} {x : V} :
    H.IsIsolated x ↔ ∀ e ∈ E(H), x ∉ e := Iff.rfl

private lemma graph_isIsolated_iff {G : SimpleGraph V} {v : V} :
    G.IsIsolated v ↔ ∀ w, ¬ G.Adj v w := by
  rw [← G.neighborSet_eq_empty, Set.eq_empty_iff_forall_notMem]
  simp only [SimpleGraph.mem_neighborSet]

/-- A hypergraph `H` is *Maker–Breaker critical* if Maker wins the Maker–Breaker game on `H`, and
Breaker wins on `H - e = H.spanningSub (E(H) \ {e})` for every hyperedge `e ∈ E(H)`. -/
def IsMakerBreakerCritical (H : Hypergraph V) : Prop :=
  H.MakerWins ∧ ∀ e ∈ E(H), (H.spanningSub (E(H) \ {e})).BreakerWins

lemma isMakerBreakerCritical_def (H : Hypergraph V) :
    IsMakerBreakerCritical H ↔
      H.MakerWins ∧ ∀ e ∈ E(H), (H.spanningSub (E(H) \ {e})).BreakerWins := Iff.rfl

@[simp, grind =] theorem isMakerBreakerCritical_iff {H : Hypergraph V} :
    IsMakerBreakerCritical H ↔
      H.MakerWins ∧ ∀ e ∈ E(H), (H.spanningSub (E(H) \ {e})).BreakerWins := Iff.rfl

private lemma image_spanningSub_sdiff_singleton_of_injOn {H : Hypergraph V} {f : V → W}
    (hf : Set.InjOn f V(H)) {e : Set V} (he : e ∈ E(H)) :
    (H.image f).spanningSub (E(H.image f) \ {f '' e}) =
      (H.spanningSub (E(H) \ {e})).image f := by
  ext x
  · simp
  · simp only [spanningSub_edgeSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      mem_edgeSet_image]
    constructor
    · rintro ⟨⟨⟨e', he', rfl⟩, hne⟩, _⟩
      refine ⟨e', ⟨⟨he', fun hEq ↦ hne (congrArg (Set.image f) hEq)⟩, he'⟩, rfl⟩
    · rintro ⟨e', ⟨⟨he', hne⟩, _⟩, rfl⟩
      have hneImg : f '' e' ≠ f '' e := fun hEq ↦
        hne ((hf.image_eq_image_iff (H.subset_vertexSet_of_mem_edgeSet he')
          (H.subset_vertexSet_of_mem_edgeSet he)).mp hEq)
      exact ⟨⟨⟨e', he', rfl⟩, hneImg⟩, ⟨e', he', rfl⟩⟩

/-- Injective vertex relabeling preserves `IsMakerBreakerCritical`. -/
theorem isMakerBreakerCritical_image_iff_of_injOn {H : Hypergraph V} {f : V → W}
    (hf : Set.InjOn f V(H)) :
    IsMakerBreakerCritical (H.image f) ↔ IsMakerBreakerCritical H := by
  rw [isMakerBreakerCritical_iff, isMakerBreakerCritical_iff, makerWins_image_iff_of_injOn hf]
  refine and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h y hy ↦ ?_⟩
  · have hB := h (f '' e) (H.image_mem_edgeSet_image he)
    rw [image_spanningSub_sdiff_singleton_of_injOn hf he,
      breakerWins_image_iff_of_injOn (by simpa using hf)] at hB
    exact hB
  · rw [mem_edgeSet_image] at hy
    obtain ⟨e, he, rfl⟩ := hy
    rw [image_spanningSub_sdiff_singleton_of_injOn hf he,
      breakerWins_image_iff_of_injOn (by simpa using hf)]
    exact h e he

/-- On a finite vertex set, Maker wins on `H` if and only if `H` contains a Maker–Breaker critical
subhypergraph. -/
theorem makerWins_iff_exists_isMakerBreakerCritical_subhypergraph {H : Hypergraph V}
    (hV : V(H).Finite) :
    H.MakerWins ↔ ∃ H', H'.IsSubhypergraph H ∧ IsMakerBreakerCritical H' := by
  refine ⟨fun hM ↦ ?_, fun ⟨H', hsub, hCrit⟩ ↦
    (isMakerBreakerCritical_iff.mp hCrit).1.mono_isSubhypergraph hsub⟩
  have hE : E(H).Finite := hV.powerset.subset H.edgeSet_subset_powerset_vertexSet
  have hFin : {S : Set (Set V) | S ⊆ E(H) ∧ (H.spanningSub S).MakerWins}.Finite :=
    hE.powerset.subset fun _ hS ↦ hS.1
  obtain ⟨S, hMin⟩ := hFin.exists_minimal ⟨E(H), Set.Subset.rfl, by simpa using hM⟩
  refine ⟨H.spanningSub S, H.isSubhypergraph_spanningSub S,
    isMakerBreakerCritical_iff.mpr ⟨hMin.prop.2, fun e he ↦ ?_⟩⟩
  have heS : e ∈ S := (mem_spanningSub_edgeSet_iff.mp he).1
  have hSpanEq : (H.spanningSub S).spanningSub (E(H.spanningSub S) \ {e}) =
      H.spanningSub (S \ {e}) := by
    ext x
    · simp
    · simp only [spanningSub_edgeSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hSE := hMin.prop.1
      grind
  rw [hSpanEq, breakerWins_iff_not_makerWins (H := H.spanningSub (S \ {e})) (by simpa using hV)]
  intro hM'
  have hEq := hMin.eq_of_subset ⟨Set.sdiff_subset.trans hMin.prop.1, hM'⟩ Set.sdiff_subset
  have heIn : e ∈ S \ {e} := hEq.symm ▸ heS
  exact heIn.2 rfl

private lemma induce_sdiff_edgeSet_eq {H : Hypergraph V} {V₀ : Set V}
    (hIso : ∀ v ∈ V₀, H.IsIsolated v) : E(H.induce (V(H) \ V₀)) = E(H) := by
  ext e
  rw [mem_induce_edgeSet_iff]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun x hxe ↦
    ⟨H.mem_vertexSet_of_mem_edgeSet he hxe, fun hx₀ ↦
      (hypergraph_isIsolated_iff.mp (hIso x hx₀)) e he hxe⟩⟩⟩

/-- Deleting any set `V₀` of isolated vertices preserves `IsMakerBreakerCritical` on a finite
hypergraph. -/
theorem isMakerBreakerCritical_iff_induce_sdiff_of_isIsolated {H : Hypergraph V}
    (hV : V(H).Finite) {V₀ : Set V} (hIso : ∀ v ∈ V₀, H.IsIsolated v) :
    IsMakerBreakerCritical H ↔ IsMakerBreakerCritical (H.induce (V(H) \ V₀)) := by
  rw [isMakerBreakerCritical_iff, isMakerBreakerCritical_iff,
    makerWins_induce_sdiff_iff_of_isIsolated hV hIso, induce_sdiff_edgeSet_eq hIso]
  refine and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  have hComm : (H.induce (V(H) \ V₀)).spanningSub (E(H) \ {e}) =
      (H.spanningSub (E(H) \ {e})).induce (V(H.spanningSub (E(H) \ {e})) \ V₀) := by
    ext x
    · simp
    · simp only [spanningSub_edgeSet, mem_induce_edgeSet_iff, Set.mem_inter_iff]
      tauto
  have hIsoSub : ∀ v ∈ V₀, (H.spanningSub (E(H) \ {e})).IsIsolated v := fun v hv e' he' ↦
    (hypergraph_isIsolated_iff.mp (hIso v hv)) e' (mem_spanningSub_edgeSet_iff.mp he').2
  rw [hComm, (breakerWins_induce_sdiff_iff_of_isIsolated (H := H.spanningSub (E(H) \ {e}))
    (by simpa using hV) hIsoSub).symm]

private lemma eq_of_isIsolated_of_vertReachable {H : Hypergraph V} {u v : V}
    (hIso : H.IsIsolated u) (hReach : H.VertReachable u v) : v = u := by
  obtain ⟨_, _, hrel⟩ := (vertReachable_def H u v).mp hReach
  have hEq : ∀ w, Relation.ReflTransGen H.Adj u w → w = u := by
    intro w hw
    induction hw with
    | refl => rfl
    | @tail b c _ hadj ih =>
      obtain ⟨e, he, hb, _⟩ := hadj
      exact False.elim ((hypergraph_isIsolated_iff.mp hIso) e he (ih ▸ hb))
  exact hEq v hrel

private lemma exists_active_component_of_isMakerBreakerCritical {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (hCrit : IsMakerBreakerCritical H) :
    ∃ C₁ ∈ H.components, (∀ e ∈ E(H), e ⊆ C₁) ∧
      ¬ (∃ v ∈ V(H), H.IsIsolated v ∧ C₁ = {v}) ∧
      ∀ C ∈ H.components, C ≠ C₁ → ∃ v ∈ V(H), H.IsIsolated v ∧ C = {v} := by
  obtain ⟨hM, hBr⟩ := isMakerBreakerCritical_iff.mp hCrit
  obtain ⟨C₁, hC₁, hMC₁⟩ := (makerWins_iff_exists_mem_components hV hne).mp hM
  have hSubSpan : (H.induce C₁).IsSubhypergraph (H.spanningSub {e ∈ E(H) | e ⊆ C₁}) := by
    rw [isSubhypergraph_iff]
    exact ⟨Set.inter_subset_left, fun e he ↦ by
      rw [mem_induce_edgeSet_iff] at he
      exact ⟨he, he.1⟩⟩
  have hMSpan : (H.spanningSub {e ∈ E(H) | e ⊆ C₁}).MakerWins :=
    hMC₁.mono_isSubhypergraph hSubSpan
  have hAllSub : ∀ e ∈ E(H), e ⊆ C₁ := by
    intro e₀ he₀
    by_contra hNotSub
    have hSubDel : (H.spanningSub {e ∈ E(H) | e ⊆ C₁}).IsSubhypergraph
        (H.spanningSub (E(H) \ {e₀})) := by
      rw [isSubhypergraph_iff]
      refine ⟨Set.Subset.rfl, fun e he ↦ ?_⟩
      rw [spanningSub_edgeSet] at he ⊢
      exact ⟨⟨he.2, fun hEq ↦ hNotSub (hEq ▸ he.1.2)⟩, he.2⟩
    exact (hMSpan.mono_isSubhypergraph hSubDel).not_breakerWins (hBr e₀ he₀)
  have hENonempty : E(H).Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have hTriv : H = trivialOn V(H) := by
      calc H = H.spanningSub E(H) := (H.spanningSub_edgeSet_self).symm
        _ = H.spanningSub ∅ := by rw [hEmp]
        _ = trivialOn V(H) := H.spanningSub_empty
    exact not_trivialOn_makerWins V(H) (hTriv ▸ hM)
  refine ⟨C₁, hC₁, hAllSub, ?_, fun C hC hneC ↦ ?_⟩
  · rintro ⟨v, _, hIsoV, hEqSing⟩
    obtain ⟨e₀, he₀⟩ := hENonempty
    obtain ⟨x, hxe₀⟩ := hne e₀ he₀
    have hxv : x = v := Set.mem_singleton_iff.mp (hEqSing ▸ hAllSub e₀ he₀ hxe₀)
    exact (hypergraph_isIsolated_iff.mp hIsoV) e₀ he₀ (hxv ▸ hxe₀)
  · obtain ⟨v, hvC⟩ := H.nonempty_of_mem_components hC
    have hvV : v ∈ V(H) := H.subset_vertexSet_of_mem_components hC hvC
    have hDisj : Disjoint C C₁ := H.pairwiseDisjoint_components hC hC₁ hneC
    have hIsoV : H.IsIsolated v := hypergraph_isIsolated_iff.mpr fun e he hve ↦
      Set.disjoint_left.mp hDisj hvC (hAllSub e he hve)
    refine ⟨v, hvV, hIsoV, ?_⟩
    rw [← H.componentOf_eq_of_mem_components hC hvC]
    ext w
    rw [mem_componentOf_iff, Set.mem_singleton_iff]
    exact ⟨eq_of_isIsolated_of_vertReachable hIsoV, fun hEq ↦ hEq.symm ▸ VertReachable.refl hvV⟩

/-- Every finite Maker–Breaker critical hypergraph with nonempty hyperedges has a unique connected
component that is not an isolated singleton, and all other components are isolated singletons. -/
theorem forall_component_eq_singleton_isIsolated_of_isMakerBreakerCritical {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (hCrit : IsMakerBreakerCritical H) :
    ∃! C₁, C₁ ∈ H.components ∧ ¬ (∃ v ∈ V(H), H.IsIsolated v ∧ C₁ = {v}) := by
  obtain ⟨C₁, hC₁, _, hNotIso, hOther⟩ :=
    exists_active_component_of_isMakerBreakerCritical hV hne hCrit
  refine ⟨C₁, ⟨hC₁, hNotIso⟩, fun C ⟨hC, hNotIsoC⟩ ↦ ?_⟩
  by_contra hneC
  exact hNotIsoC (hOther C hC hneC)

/-- If a finite Maker–Breaker critical hypergraph with nonempty hyperedges is disconnected, then it
has at least two components and every component except one is an isolated vertex. -/
theorem disconnected_isMakerBreakerCritical_components {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hCrit : IsMakerBreakerCritical H) (hDisc : ¬ H.IsConnected) :
    ∃ C₁ ∈ H.components, (∃ C₂ ∈ H.components, C₂ ≠ C₁) ∧
      ∀ C ∈ H.components, C ≠ C₁ → ∃ v ∈ V(H), H.IsIsolated v ∧ C = {v} := by
  obtain ⟨C₁, hC₁, _, _, hOther⟩ :=
    exists_active_component_of_isMakerBreakerCritical hV hne hCrit
  refine ⟨C₁, hC₁, ?_, hOther⟩
  have hVne : V(H).Nonempty :=
    (H.nonempty_of_mem_components hC₁).mono (H.subset_vertexSet_of_mem_components hC₁)
  rw [isConnected_def] at hDisc
  push Not at hDisc
  obtain ⟨u, hu, v, hv, hNotReach⟩ := hDisc hVne
  have hneComp : H.componentOf u ≠ H.componentOf v :=
    fun hEq ↦ hNotReach ((H.componentOf_eq_componentOf_iff hu).mp hEq)
  by_cases huC₁ : H.componentOf u = C₁
  · exact ⟨H.componentOf v, H.componentOf_mem_components hv,
      fun hEq ↦ hneComp (huC₁.trans hEq.symm)⟩
  · exact ⟨H.componentOf u, H.componentOf_mem_components hu, huC₁⟩

/-- A hypergraph `H` is *atomic Maker–Breaker critical* if `H` is Maker–Breaker critical and has no
isolated vertices in `V(H)`. -/
def IsAtomicMakerBreakerCritical (H : Hypergraph V) : Prop :=
  IsMakerBreakerCritical H ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v

lemma isAtomicMakerBreakerCritical_def (H : Hypergraph V) :
    IsAtomicMakerBreakerCritical H ↔
      IsMakerBreakerCritical H ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v := Iff.rfl

@[simp, grind =] theorem isAtomicMakerBreakerCritical_iff {H : Hypergraph V} :
    IsAtomicMakerBreakerCritical H ↔
      IsMakerBreakerCritical H ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v := Iff.rfl

/-- Injective vertex relabeling preserves `IsAtomicMakerBreakerCritical`. -/
theorem isAtomicMakerBreakerCritical_image_iff_of_injOn {H : Hypergraph V} {f : V → W}
    (hf : Set.InjOn f V(H)) :
    IsAtomicMakerBreakerCritical (H.image f) ↔ IsAtomicMakerBreakerCritical H := by
  rw [isAtomicMakerBreakerCritical_iff, isAtomicMakerBreakerCritical_iff,
    isMakerBreakerCritical_image_iff_of_injOn hf]
  refine and_congr_right fun _ ↦ ⟨fun h v hv hIso ↦ ?_, fun h y hy hIso ↦ ?_⟩
  · refine h (f v) (Set.mem_image_of_mem f hv) (hypergraph_isIsolated_iff.mpr ?_)
    rintro _ ⟨e, he, rfl⟩ ⟨x, hxe, hEq⟩
    exact (hypergraph_isIsolated_iff.mp hIso) e he
      (hf (H.mem_vertexSet_of_mem_edgeSet he hxe) hv hEq ▸ hxe)
  · obtain ⟨v, hv, rfl⟩ := hy
    refine h v hv (hypergraph_isIsolated_iff.mpr fun e he hve ↦ ?_)
    exact (hypergraph_isIsolated_iff.mp hIso) (f '' e) (H.image_mem_edgeSet_image he)
      (Set.mem_image_of_mem f hve)

/-- On a finite vertex set, Maker wins on `H` if and only if `H` contains an atomic Maker–Breaker
critical subhypergraph. -/
theorem makerWins_iff_exists_isAtomicMakerBreakerCritical_subhypergraph {H : Hypergraph V}
    (hV : V(H).Finite) :
    H.MakerWins ↔ ∃ H', H'.IsSubhypergraph H ∧ IsAtomicMakerBreakerCritical H' := by
  refine ⟨fun hM ↦ ?_, fun ⟨H', hsub, hAtom⟩ ↦ ?_⟩
  · obtain ⟨H₁, hsub₁, hCrit₁⟩ :=
      (makerWins_iff_exists_isMakerBreakerCritical_subhypergraph hV).mp hM
    let V₀ : Set V := {v ∈ V(H₁) | H₁.IsIsolated v}
    have hV₁ : V(H₁).Finite := hV.subset (isSubhypergraph_iff.mp hsub₁).1
    have hIso₀ : ∀ v ∈ V₀, H₁.IsIsolated v := fun _ hv ↦ hv.2
    refine ⟨H₁.induce (V(H₁) \ V₀), (H₁.isSubhypergraph_induce _).trans hsub₁,
      isAtomicMakerBreakerCritical_iff.mpr
        ⟨(isMakerBreakerCritical_iff_induce_sdiff_of_isIsolated hV₁ hIso₀).mp hCrit₁, ?_⟩⟩
    intro v hv hIsoInd
    rw [induce_vertexSet] at hv
    have hNotIso₁ : ¬ H₁.IsIsolated v := fun hIso₁ ↦ hv.2.2 ⟨hv.1, hIso₁⟩
    rw [hypergraph_isIsolated_iff] at hNotIso₁ hIsoInd
    push Not at hNotIso₁
    obtain ⟨e, he, hve⟩ := hNotIso₁
    exact hIsoInd e (induce_sdiff_edgeSet_eq hIso₀ ▸ he) hve
  · exact (isMakerBreakerCritical_iff.mp
      (isAtomicMakerBreakerCritical_iff.mp hAtom).1).1.mono_isSubhypergraph hsub

/-- Every finite atomic Maker–Breaker critical hypergraph with nonempty hyperedges is connected. -/
theorem IsAtomicMakerBreakerCritical.isConnected {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hAtom : IsAtomicMakerBreakerCritical H) : H.IsConnected := by
  obtain ⟨hCrit, hNoIso⟩ := isAtomicMakerBreakerCritical_iff.mp hAtom
  by_contra hDisc
  obtain ⟨C₁, _, ⟨C₂, hC₂, hne₂⟩, hOther⟩ :=
    disconnected_isMakerBreakerCritical_components hV hne hCrit hDisc
  obtain ⟨v, hv, hIsoV, _⟩ := hOther C₂ hC₂ hne₂
  exact hNoIso v hv hIsoV

end CriticalHypergraphs

/-! ### 2. Hypergraph Bridge and MBD Critical Graphs (Sections 3 and 6.3) -/

section MBDCriticalGraphs
variable {V : Type*}

/-- In any MBD critical predominated graph `(G, D)`, distinct non-predominated vertices have
distinct closed neighborhoods in `G`. -/
theorem IsMBDCritical.injOn_closedNeighborSet_compl {G : SimpleGraph V} {D : Set V}
    (h : IsMBDCritical G D) : Set.InjOn G.closedNeighborSet Dᶜ := by
  obtain ⟨hSt, hDom⟩ := isMBDCritical_iff.mp h
  intro u hu v hv hEq
  by_contra huv
  have hSame : closedNeighborHypergraph G (insert u D) = closedNeighborHypergraph G D := by
    ext x
    · simp
    · simp only [mem_closedNeighborHypergraph_edgeSet_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, fun hwD ↦ hw (Or.inr hwD), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        by_cases hwu : w = u
        · subst hwu
          exact ⟨v, fun hvu ↦ hvu.elim (Ne.symm huv) hv, hEq.symm⟩
        · exact ⟨w, fun hwu' ↦ hwu'.elim hwu hw, rfl⟩
  have hM : (closedNeighborHypergraph G D).MakerWins :=
    stallerWins_iff_makerWins_closedNeighborHypergraph.mp hSt
  have hB : (closedNeighborHypergraph G D).BreakerWins :=
    hSame ▸ dominatorWins_iff_breakerWins_closedNeighborHypergraph.mp (hDom u hu)
  exact hM.not_breakerWins hB

/-- If `(G, D)` is MBD critical, then its predominated closed-neighborhood hypergraph `𝒩(G, D)` is
Maker–Breaker critical. -/
theorem IsMBDCritical.isMakerBreakerCritical_closedNeighborHypergraph {G : SimpleGraph V}
    {D : Set V} (h : IsMBDCritical G D) :
    IsMakerBreakerCritical (closedNeighborHypergraph G D) := by
  have hInj := h.injOn_closedNeighborSet_compl
  obtain ⟨hSt, hDom⟩ := isMBDCritical_iff.mp h
  refine isMakerBreakerCritical_iff.mpr
    ⟨stallerWins_iff_makerWins_closedNeighborHypergraph.mp hSt, fun e he ↦ ?_⟩
  rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
  obtain ⟨v, hv, rfl⟩ := he
  have hSpan : (closedNeighborHypergraph G D).spanningSub
      (E(closedNeighborHypergraph G D) \ {G.closedNeighborSet v}) =
        closedNeighborHypergraph G (insert v D) := by
    ext x
    · simp
    · simp only [spanningSub_edgeSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        mem_closedNeighborHypergraph_edgeSet_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨⟨⟨w, hw, rfl⟩, hne⟩, _⟩
        exact ⟨w, fun hw' ↦ hw'.elim (fun hEq ↦ hne (congrArg G.closedNeighborSet hEq)) hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have hwD : w ∉ D := fun hwD ↦ hw (Or.inr hwD)
        have hwv : w ≠ v := fun hEq ↦ hw (Or.inl hEq)
        exact ⟨⟨⟨w, hwD, rfl⟩, fun hEq ↦ hwv (hInj hwD hv hEq)⟩, ⟨w, hwD, rfl⟩⟩
  rw [hSpan]
  exact dominatorWins_iff_breakerWins_closedNeighborHypergraph.mp (hDom v hv)

/-- If `(G, D)` is atomic MBD critical, then `𝒩(G, D)` is atomic Maker–Breaker critical. -/
theorem IsAtomicMBDCritical.isAtomicMakerBreakerCritical_closedNeighborHypergraph
    {G : SimpleGraph V} {D : Set V} (h : IsAtomicMBDCritical G D) :
    IsAtomicMakerBreakerCritical (closedNeighborHypergraph G D) := by
  obtain ⟨hCrit, hIndep, hNoIso⟩ := isAtomicMBDCritical_iff.mp h
  refine isAtomicMakerBreakerCritical_iff.mpr
    ⟨hCrit.isMakerBreakerCritical_closedNeighborHypergraph, fun u _ hIso ↦ ?_⟩
  by_cases hu : u ∈ D
  · obtain ⟨w, hadj⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hNoIso u hu)
    have hw : w ∉ D := fun hwD ↦ hIndep hu hwD hadj.ne hadj
    exact (hypergraph_isIsolated_iff.mp hIso) (G.closedNeighborSet w)
      (closedNeighborSet_mem_closedNeighborHypergraph hw)
      ((G.mem_closedNeighborSet w u).mpr (Or.inr hadj.symm))
  · exact (hypergraph_isIsolated_iff.mp hIso) (G.closedNeighborSet u)
      (closedNeighborSet_mem_closedNeighborHypergraph hu) (G.self_mem_closedNeighborSet u)

/-- Deleting any set `S` of edges whose endpoints lie in `D` leaves `𝒩(G, D)` unchanged. -/
theorem closedNeighborHypergraph_deleteEdges_eq {G : SimpleGraph V} {S : Set (Sym2 V)} {D : Set V}
    (hSD : ∀ e ∈ S, ∀ x ∈ e, x ∈ D) :
    closedNeighborHypergraph (G.deleteEdges S) D = closedNeighborHypergraph G D := by
  have hN : ∀ v, v ∉ D → (G.deleteEdges S).closedNeighborSet v = G.closedNeighborSet v := by
    intro v hv
    ext w
    simp only [SimpleGraph.mem_closedNeighborSet, SimpleGraph.deleteEdges_adj]
    exact or_congr_right ⟨fun h ↦ h.1, fun hadj ↦
      ⟨hadj, fun hs ↦ hv (hSD s(v, w) hs v (Sym2.mem_mk_left v w))⟩⟩
  ext x
  · simp
  · simp only [mem_closedNeighborHypergraph_edgeSet_iff]
    exact exists_congr fun v ↦ and_congr_right fun hv ↦ by rw [hN v hv]

/-- Deleting edges inside `D` preserves `StallerWins`. -/
theorem stallerWins_deleteEdges_iff {G : SimpleGraph V} {S : Set (Sym2 V)} {D : Set V}
    (hSD : ∀ e ∈ S, ∀ x ∈ e, x ∈ D) :
    StallerWins (G.deleteEdges S) D ↔ StallerWins G D := by
  rw [stallerWins_iff_makerWins_closedNeighborHypergraph,
    stallerWins_iff_makerWins_closedNeighborHypergraph,
    closedNeighborHypergraph_deleteEdges_eq hSD]

/-- Deleting edges inside `D` preserves `DominatorWins`. -/
theorem dominatorWins_deleteEdges_iff {G : SimpleGraph V} {S : Set (Sym2 V)} {D : Set V}
    (hSD : ∀ e ∈ S, ∀ x ∈ e, x ∈ D) :
    DominatorWins (G.deleteEdges S) D ↔ DominatorWins G D := by
  rw [dominatorWins_iff_breakerWins_closedNeighborHypergraph,
    dominatorWins_iff_breakerWins_closedNeighborHypergraph,
    closedNeighborHypergraph_deleteEdges_eq hSD]

/-- Deleting edges inside `D` preserves `IsMBDCritical`. -/
theorem isMBDCritical_deleteEdges_iff {G : SimpleGraph V} {S : Set (Sym2 V)} {D : Set V}
    (hSD : ∀ e ∈ S, ∀ x ∈ e, x ∈ D) :
    IsMBDCritical (G.deleteEdges S) D ↔ IsMBDCritical G D := by
  rw [isMBDCritical_iff, isMBDCritical_iff, stallerWins_deleteEdges_iff hSD]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦
    dominatorWins_deleteEdges_iff fun e he x hx ↦ Set.mem_insert_of_mem v (hSD e he x hx)

/-- Deleting a single edge `e` with both endpoints in `D` preserves `StallerWins`. -/
theorem stallerWins_deleteEdges_singleton_iff {G : SimpleGraph V} {e : Sym2 V} {D : Set V}
    (heD : ∀ x ∈ e, x ∈ D) :
    StallerWins (G.deleteEdges {e}) D ↔ StallerWins G D :=
  stallerWins_deleteEdges_iff fun _ hEq ↦ hEq ▸ heD

/-- Deleting a single edge `e` with both endpoints in `D` preserves `IsMBDCritical`. -/
theorem isMBDCritical_deleteEdges_singleton_iff {G : SimpleGraph V} {e : Sym2 V} {D : Set V}
    (heD : ∀ x ∈ e, x ∈ D) :
    IsMBDCritical (G.deleteEdges {e}) D ↔ IsMBDCritical G D :=
  isMBDCritical_deleteEdges_iff fun _ hEq ↦ hEq ▸ heD

/-- Deleting an edge `s(u, u')` between `u ∈ D` and `u' ∈ D` preserves `StallerWins`. -/
theorem stallerWins_deleteEdges_pair_iff {G : SimpleGraph V} {D : Set V} {u u' : V}
    (hu : u ∈ D) (hu' : u' ∈ D) :
    StallerWins (G.deleteEdges {s(u, u')}) D ↔ StallerWins G D :=
  stallerWins_deleteEdges_singleton_iff fun _ hx ↦
    (Sym2.mem_iff.mp hx).elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hu')

/-- Deleting an edge `s(u, u')` between `u ∈ D` and `u' ∈ D` preserves `IsMBDCritical`. -/
theorem isMBDCritical_deleteEdges_pair_iff {G : SimpleGraph V} {D : Set V} {u u' : V}
    (hu : u ∈ D) (hu' : u' ∈ D) :
    IsMBDCritical (G.deleteEdges {s(u, u')}) D ↔ IsMBDCritical G D :=
  isMBDCritical_deleteEdges_singleton_iff fun _ hx ↦
    (Sym2.mem_iff.mp hx).elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hu')

private lemma isIsolated_closedNeighborHypergraph_of_subset {G : SimpleGraph V} {D U₀ : Set V}
    (hU₀ : U₀ ⊆ D) (hIso : ∀ u ∈ U₀, G.IsIsolated u) {u : V} (hu₀ : u ∈ U₀) :
    (closedNeighborHypergraph G D).IsIsolated u := by
  refine hypergraph_isIsolated_iff.mpr fun e he huv ↦ ?_
  rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
  obtain ⟨v, hv, rfl⟩ := he
  rcases (G.mem_closedNeighborSet v u).mp huv with rfl | hadj
  · exact hv (hU₀ hu₀)
  · exact (graph_isIsolated_iff.mp (hIso u hu₀)) v hadj.symm

private lemma image_closedNeighborSet_induce_compl {G : SimpleGraph V} {U₀ : Set V}
    (hIso : ∀ u ∈ U₀, G.IsIsolated u) {v : V} (hv₀ : v ∈ U₀ᶜ) :
    Subtype.val '' (G.induce U₀ᶜ).closedNeighborSet ⟨v, hv₀⟩ = G.closedNeighborSet v := by
  ext w
  simp only [Set.mem_image, SimpleGraph.mem_closedNeighborSet, SimpleGraph.induce_adj,
    Subtype.exists]
  constructor
  · rintro ⟨y, _, hEq | hadj, rfl⟩
    · exact Or.inl (congrArg Subtype.val hEq)
    · exact Or.inr hadj
  · rintro (rfl | hadj)
    · exact ⟨w, hv₀, Or.inl rfl, rfl⟩
    · have hw₀ : w ∈ U₀ᶜ := fun hwU₀ ↦ (graph_isIsolated_iff.mp (hIso w hwU₀)) v hadj.symm
      exact ⟨w, hw₀, Or.inr hadj, rfl⟩

private lemma image_closedNeighborHypergraph_induce_compl {G : SimpleGraph V} {D U₀ : Set V}
    (hU₀ : U₀ ⊆ D) (hIso : ∀ u ∈ U₀, G.IsIsolated u) :
    (closedNeighborHypergraph (G.induce U₀ᶜ) {x : (U₀ᶜ : Set V) | x.1 ∈ D}).image Subtype.val =
      (closedNeighborHypergraph G D).induce (V(closedNeighborHypergraph G D) \ U₀) := by
  have hIsoH : ∀ u ∈ U₀, (closedNeighborHypergraph G D).IsIsolated u := fun u hu₀ ↦
    isIsolated_closedNeighborHypergraph_of_subset hU₀ hIso hu₀
  ext x
  · simp [Hypergraph.image_vertexSet, Set.compl_eq_univ_sdiff]
  · rw [induce_sdiff_edgeSet_eq hIsoH]
    simp only [mem_edgeSet_image, mem_closedNeighborHypergraph_edgeSet_iff]
    constructor
    · rintro ⟨_, ⟨⟨v, hv₀⟩, hvD, rfl⟩, rfl⟩
      exact ⟨v, hvD, (image_closedNeighborSet_induce_compl hIso hv₀).symm⟩
    · rintro ⟨v, hvD, rfl⟩
      have hv₀ : v ∈ U₀ᶜ := fun hvU₀ ↦ hvD (hU₀ hvU₀)
      exact ⟨(G.induce U₀ᶜ).closedNeighborSet ⟨v, hv₀⟩, ⟨⟨v, hv₀⟩, hvD, rfl⟩,
        image_closedNeighborSet_induce_compl hIso hv₀⟩

/-- Deleting any subset `U₀ ⊆ D` of vertices isolated in `G` preserves `StallerWins` on a finite
graph. -/
theorem stallerWins_induce_compl_iff [Finite V] {G : SimpleGraph V} {D U₀ : Set V}
    (hU₀ : U₀ ⊆ D) (hIso : ∀ u ∈ U₀, G.IsIsolated u) :
    StallerWins (G.induce U₀ᶜ) {x : (U₀ᶜ : Set V) | x.1 ∈ D} ↔ StallerWins G D := by
  have hIsoH : ∀ u ∈ U₀, (closedNeighborHypergraph G D).IsIsolated u := fun u hu₀ ↦
    isIsolated_closedNeighborHypergraph_of_subset hU₀ hIso hu₀
  rw [stallerWins_iff_makerWins_closedNeighborHypergraph,
    stallerWins_iff_makerWins_closedNeighborHypergraph,
    ← makerWins_image_iff_of_injOn Subtype.val_injective.injOn,
    image_closedNeighborHypergraph_induce_compl hU₀ hIso,
    makerWins_induce_sdiff_iff_of_isIsolated (Set.toFinite _) hIsoH]

/-- Deleting any subset `U₀ ⊆ D` of vertices isolated in `G` preserves `DominatorWins` on a finite
graph. -/
theorem dominatorWins_induce_compl_iff [Finite V] {G : SimpleGraph V} {D U₀ : Set V}
    (hU₀ : U₀ ⊆ D) (hIso : ∀ u ∈ U₀, G.IsIsolated u) :
    DominatorWins (G.induce U₀ᶜ) {x : (U₀ᶜ : Set V) | x.1 ∈ D} ↔ DominatorWins G D := by
  rw [dominatorWins_iff_not_stallerWins, dominatorWins_iff_not_stallerWins,
    stallerWins_induce_compl_iff hU₀ hIso]

/-- Deleting any subset `U₀ ⊆ D` of vertices isolated in `G` preserves `IsMBDCritical` on a finite
graph. -/
theorem isMBDCritical_induce_compl_iff [Finite V] {G : SimpleGraph V} {D U₀ : Set V}
    (hU₀ : U₀ ⊆ D) (hIso : ∀ u ∈ U₀, G.IsIsolated u) :
    IsMBDCritical (G.induce U₀ᶜ) {x : (U₀ᶜ : Set V) | x.1 ∈ D} ↔ IsMBDCritical G D := by
  rw [isMBDCritical_iff, isMBDCritical_iff, stallerWins_induce_compl_iff hU₀ hIso]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · have hv₀ : v ∈ U₀ᶜ := fun hvU₀ ↦ hv (hU₀ hvU₀)
    have hIns : (insert (⟨v, hv₀⟩ : (U₀ᶜ : Set V)) {x : (U₀ᶜ : Set V) | x.1 ∈ D}) =
        {x : (U₀ᶜ : Set V) | x.1 ∈ insert v D} := by
      ext ⟨y, _⟩; simp
    have hDom := h ⟨v, hv₀⟩ hv
    rwa [hIns, dominatorWins_induce_compl_iff (hU₀.trans (Set.subset_insert v D)) hIso] at hDom
  · have hIns : (insert x {y : (U₀ᶜ : Set V) | y.1 ∈ D}) =
        {y : (U₀ᶜ : Set V) | y.1 ∈ insert x.1 D} := by
      ext ⟨y, _⟩; simp [Subtype.ext_iff]
    rw [hIns, dominatorWins_induce_compl_iff (hU₀.trans (Set.subset_insert x.1 D)) hIso]
    exact h x.1 hx

/-- Deleting a predominated isolated vertex `u ∈ D` preserves `StallerWins` on a finite graph. -/
theorem stallerWins_induce_compl_singleton_iff [Finite V] {G : SimpleGraph V} {D : Set V} {u : V}
    (huD : u ∈ D) (hIso : G.IsIsolated u) :
    StallerWins (G.induce ({u}ᶜ : Set V)) {x : ({u}ᶜ : Set V) | x.1 ∈ D} ↔ StallerWins G D :=
  stallerWins_induce_compl_iff (Set.singleton_subset_iff.mpr huD)
    fun _ hEq ↦ (Set.mem_singleton_iff.mp hEq) ▸ hIso

/-- Deleting a predominated isolated vertex `u ∈ D` preserves `IsMBDCritical` on a finite graph. -/
theorem isMBDCritical_induce_compl_singleton_iff [Finite V] {G : SimpleGraph V} {D : Set V}
    {u : V} (huD : u ∈ D) (hIso : G.IsIsolated u) :
    IsMBDCritical (G.induce ({u}ᶜ : Set V)) {x : ({u}ᶜ : Set V) | x.1 ∈ D} ↔
      IsMBDCritical G D :=
  isMBDCritical_induce_compl_iff (Set.singleton_subset_iff.mpr huD)
    fun _ hEq ↦ (Set.mem_singleton_iff.mp hEq) ▸ hIso

private lemma reachable_of_vertReachable_closedNeighborHypergraph {G : SimpleGraph V} {D : Set V}
    {u v : V} (hReach : (closedNeighborHypergraph G D).VertReachable u v) : G.Reachable u v := by
  obtain ⟨_, _, hrel⟩ := (vertReachable_def (closedNeighborHypergraph G D) u v).mp hReach
  have hMap : ∀ w, Relation.ReflTransGen (closedNeighborHypergraph G D).Adj u w →
      G.Reachable u w := by
    intro w hw
    induction hw with
    | refl => exact SimpleGraph.Reachable.refl u
    | @tail x y _ hadj ih =>
      obtain ⟨e, he, hx, hy⟩ := hadj
      rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
      obtain ⟨z, _, rfl⟩ := he
      have hzx : G.Reachable z x :=
        ((G.mem_closedNeighborSet z x).mp hx).elim
          (fun hEq ↦ hEq.symm ▸ SimpleGraph.Reachable.refl z) (·.reachable)
      have hzy : G.Reachable z y :=
        ((G.mem_closedNeighborSet z y).mp hy).elim
          (fun hEq ↦ hEq.symm ▸ SimpleGraph.Reachable.refl z) (·.reachable)
      exact ih.trans (hzx.symm.trans hzy)
  exact hMap v hrel

/-- On a finite MBD critical graph `(G, D)`, any two non-predominated vertices `u ∉ D` and `v ∉ D`
lie in the same connected component of `G`. -/
theorem reachable_of_notMem_of_isMBDCritical [Finite V] {G : SimpleGraph V} {D : Set V}
    (hCrit : IsMBDCritical G D) {u v : V} (hu : u ∉ D) (hv : v ∉ D) : G.Reachable u v := by
  let H := closedNeighborHypergraph G D
  have hMBCrit : IsMakerBreakerCritical H :=
    hCrit.isMakerBreakerCritical_closedNeighborHypergraph
  obtain ⟨C₁, hC₁, _, _, hOther⟩ :=
    exists_active_component_of_isMakerBreakerCritical (Set.toFinite _)
      (hasNonemptyEdges_closedNeighborHypergraph G D) hMBCrit
  have hCompEq : ∀ x, x ∉ D → H.componentOf x = C₁ := by
    intro x hx
    have hxV : x ∈ V(H) := by simp [H]
    by_contra hneC
    obtain ⟨w, _, hIsoW, hSing⟩ := hOther (H.componentOf x) (H.componentOf_mem_components hxV) hneC
    have hxw : x = w := Set.mem_singleton_iff.mp (hSing ▸ H.mem_componentOf_self hxV)
    exact (hypergraph_isIsolated_iff.mp (hxw ▸ hIsoW)) (G.closedNeighborSet x)
      (closedNeighborSet_mem_closedNeighborHypergraph hx) (G.self_mem_closedNeighborSet x)
  have huV : u ∈ V(H) := by simp [H]
  have hVertReach : H.VertReachable u v :=
    (H.componentOf_eq_componentOf_iff huV).mp ((hCompEq u hu).trans (hCompEq v hv).symm)
  exact reachable_of_vertReachable_closedNeighborHypergraph hVertReach

/-- Every finite MBD critical graph `(G, D)` has a connected component containing `V(G) \ D`. -/
theorem exists_connectedComponent_of_isMBDCritical [Finite V] {G : SimpleGraph V} {D : Set V}
    (hCrit : IsMBDCritical G D) :
    ∃ c : G.ConnectedComponent, ∀ v, v ∉ D → G.connectedComponentMk v = c := by
  obtain ⟨hSt, _⟩ := isMBDCritical_iff.mp hCrit
  have hNotUniv : D ≠ Set.univ := fun hEq ↦ not_stallerWins_univ G (hEq ▸ hSt)
  obtain ⟨u₀, hu₀⟩ := Set.nonempty_compl.mpr hNotUniv
  exact ⟨G.connectedComponentMk u₀, fun v hv ↦
    SimpleGraph.ConnectedComponent.eq.mpr (reachable_of_notMem_of_isMBDCritical hCrit hv hu₀)⟩

/-- If a finite graph `G` is disconnected and `(G, D)` is MBD critical, then all vertices outside
`D` belong to a single connected component `c` of `G`, `G` has another component `c' ≠ c`, and
every component `c' ≠ c` is entirely predominated (`c'.supp ⊆ D`). -/
theorem disconnected_isMBDCritical_connectedComponents [Finite V] {G : SimpleGraph V} {D : Set V}
    (hDisc : ¬ G.Connected) (hCrit : IsMBDCritical G D) :
    ∃ c : G.ConnectedComponent, (∃ c' : G.ConnectedComponent, c' ≠ c) ∧
      (∀ v, v ∉ D → G.connectedComponentMk v = c) ∧
      ∀ c' : G.ConnectedComponent, c' ≠ c → c'.supp ⊆ D := by
  obtain ⟨c, hc⟩ := exists_connectedComponent_of_isMBDCritical hCrit
  obtain ⟨u₀⟩ := c.nonempty_supp
  refine ⟨c, ?_, hc, fun c' hne v hv ↦ ?_⟩
  · have hNotPre : ¬ G.Preconnected := fun hPre ↦ hDisc (@SimpleGraph.Connected.mk V G hPre ⟨u₀⟩)
    have hNotAll : ∃ x y : V, ¬ G.Reachable x y := by
      by_contra hAll
      push Not at hAll
      exact hNotPre hAll
    obtain ⟨x, y, hxy⟩ := hNotAll
    have hneMk : G.connectedComponentMk x ≠ G.connectedComponentMk y :=
      fun hEq ↦ hxy (SimpleGraph.ConnectedComponent.eq.mp hEq)
    by_cases hxc : G.connectedComponentMk x = c
    · exact ⟨G.connectedComponentMk y, fun hEq ↦ hneMk (hxc.trans hEq.symm)⟩
    · exact ⟨G.connectedComponentMk x, hxc⟩
  · by_contra hvD
    exact hne ((SimpleGraph.ConnectedComponent.mem_supp_iff c' v).mp hv ▸ (hc v hvD))

/-! ### 3. Atomic MBD Critical Graphs and Atomic Core Reduction (Section 3) -/

/-- On a `1`-vertex graph (`P_1`), `(G, ∅)` is atomic MBD critical. -/
theorem isAtomicMBDCritical_bot_empty [Unique V] (G : SimpleGraph V) :
    IsAtomicMBDCritical G ∅ := by
  refine isAtomicMBDCritical_iff.mpr ⟨isMBDCritical_iff.mpr ⟨?_, fun v _ ↦ ?_⟩, ?_, by simp⟩
  · rw [stallerWins_iff]
    exact .now (default : V) (by simp) (v := (default : V)) (Set.notMem_empty _) fun x _ ↦
      (Unique.eq_default x).symm ▸ Set.mem_insert (default : V) ∅
  · have hUniv : insert v (∅ : Set V) = Set.univ := by
      ext x; simp [Subsingleton.elim x v]
    rw [hUniv]
    exact dominatorWins_univ G
  · simp [SimpleGraph.isIndepSet_iff]

private lemma eq_of_isIsolated_of_reachable {G : SimpleGraph V} {u v : V}
    (hIso : G.IsIsolated u) (hReach : G.Reachable u v) : v = u := by
  obtain ⟨p⟩ := hReach
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim ((graph_isIsolated_iff.mp hIso) _ hadj)

/-- `(P_1, ∅)` is the unique finite atomic MBD critical graph containing an isolated vertex: if
`(G, D)` is atomic MBD critical and `u` is isolated in `G`, then `V` is a subsingleton, `D = ∅`,
and `G = ⊥`. -/
theorem subsingleton_and_eq_empty_of_isAtomicMBDCritical_of_isIsolated [Finite V]
    {G : SimpleGraph V} {D : Set V} (hAtom : IsAtomicMBDCritical G D) {u : V}
    (hIso : G.IsIsolated u) : Subsingleton V ∧ D = ∅ ∧ G = ⊥ := by
  obtain ⟨hCrit, hIndep, hNoIso⟩ := isAtomicMBDCritical_iff.mp hAtom
  have huD : u ∉ D := fun hu ↦ hNoIso u hu hIso
  have hNotMemEq : ∀ w, w ∉ D → w = u := fun w hw ↦
    eq_of_isIsolated_of_reachable hIso (reachable_of_notMem_of_isMBDCritical hCrit huD hw)
  have hEmpty : D = ∅ := by
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hvD
    obtain ⟨w, hadj⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hNoIso v hvD)
    have hwD : w ∉ D := fun hw ↦ hIndep hvD hw hadj.ne hadj
    exact (graph_isIsolated_iff.mp hIso) v (hNotMemEq w hwD ▸ hadj.symm)
  have hSub : Subsingleton V :=
    ⟨fun x y ↦ (hNotMemEq x (hEmpty ▸ Set.notMem_empty x)).trans
      (hNotMemEq y (hEmpty ▸ Set.notMem_empty y)).symm⟩
  refine ⟨hSub, hEmpty, ?_⟩
  ext x y
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  exact hadj.ne (Subsingleton.elim x y)

/-- Every finite atomic MBD critical graph is connected. -/
theorem IsAtomicMBDCritical.connected [Finite V] {G : SimpleGraph V} {D : Set V}
    (hAtom : IsAtomicMBDCritical G D) : G.Connected := by
  obtain ⟨hCrit, hIndep, hNoIso⟩ := isAtomicMBDCritical_iff.mp hAtom
  obtain ⟨hSt, _⟩ := isMBDCritical_iff.mp hCrit
  have hNotUniv : D ≠ Set.univ := fun hEq ↦ not_stallerWins_univ G (hEq ▸ hSt)
  obtain ⟨u₀, hu₀⟩ := Set.nonempty_compl.mpr hNotUniv
  refine @SimpleGraph.Connected.mk V G (fun x y ↦ ?_) ⟨u₀⟩
  have hReach : ∀ v, G.Reachable u₀ v := fun v ↦ by
    by_cases hv : v ∈ D
    · obtain ⟨w, hadj⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hNoIso v hv)
      have hw : w ∉ D := fun hwD ↦ hIndep hv hwD hadj.ne hadj
      exact (reachable_of_notMem_of_isMBDCritical hCrit hu₀ hw).trans hadj.symm.reachable
    · exact reachable_of_notMem_of_isMBDCritical hCrit hu₀ hv
  exact (hReach x).symm.trans (hReach y)

/-- Vertex set of the atomic core obtained from `(G, D)` by deleting all edges inside `D` and
then removing all predominated vertices that are isolated in the resulting graph. -/
def atomicCoreVerts (G : SimpleGraph V) (D : Set V) : Set V :=
  {v : V | ¬ (v ∈ D ∧ (G.deleteEdges {e : Sym2 V | ∀ x ∈ e, x ∈ D}).IsIsolated v)}

@[simp, grind =] theorem mem_atomicCoreVerts_iff {G : SimpleGraph V} {D : Set V} {v : V} :
    v ∈ atomicCoreVerts G D ↔
      ¬ (v ∈ D ∧ (G.deleteEdges {e : Sym2 V | ∀ x ∈ e, x ∈ D}).IsIsolated v) := by
  change v ∈ {v : V | ¬ (v ∈ D ∧
    (G.deleteEdges {e : Sym2 V | ∀ x ∈ e, x ∈ D}).IsIsolated v)} ↔ _
  rfl

/-- `atomicCoreVerts G D` coincides with the union `⋃ x ∈ Dᶜ, N_G[x]` of closed neighborhoods of
non-predominated vertices. -/
theorem atomicCoreVerts_eq_biUnion_closedNeighborSet (G : SimpleGraph V) (D : Set V) :
    atomicCoreVerts G D = ⋃ x ∈ Dᶜ, G.closedNeighborSet x := by
  ext v
  rw [mem_atomicCoreVerts_iff]
  simp only [Set.mem_iUnion, Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet]
  by_cases hv : v ∈ D
  · simp only [hv, true_and, ← SimpleGraph.exists_adj_iff_not_isIsolated,
      SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hadj, hNotAll⟩
      refine ⟨x, fun hxD ↦ hNotAll fun z hz ↦ ?_, Or.inr hadj.symm⟩
      exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ hv) (fun h ↦ h ▸ hxD)
    · rintro ⟨x, hxD, rfl | hadj⟩
      · exact False.elim (hxD hv)
      · exact ⟨x, hadj.symm, fun hAll ↦ hxD (hAll x (Sym2.mem_mk_right v x))⟩
  · exact ⟨fun _ ↦ ⟨v, hv, Or.inl rfl⟩, fun _ h ↦ hv h.1⟩

/-- The atomic-core graph `G'` on `atomicCoreVerts G D`, obtained by deleting all edges with both
endpoints in `D` and inducing on `atomicCoreVerts G D`. -/
def atomicCoreGraph (G : SimpleGraph V) (D : Set V) : SimpleGraph (atomicCoreVerts G D) :=
  (G.deleteEdges {e : Sym2 V | ∀ x ∈ e, x ∈ D}).induce (atomicCoreVerts G D)

@[simp, grind =] theorem atomicCoreGraph_adj {G : SimpleGraph V} {D : Set V}
    {x y : atomicCoreVerts G D} :
    (atomicCoreGraph G D).Adj x y ↔ G.Adj x.1 y.1 ∧ ¬ (x.1 ∈ D ∧ y.1 ∈ D) := by
  change ((G.deleteEdges {e : Sym2 V | ∀ z ∈ e, z ∈ D}).induce (atomicCoreVerts G D)).Adj x y ↔ _
  simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ not_congr ⟨fun hAll ↦ ⟨hAll x.1 (Sym2.mem_mk_left _ _),
    hAll y.1 (Sym2.mem_mk_right _ _)⟩, fun ⟨hx, hy⟩ z hz ↦ ?_⟩
  exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)

/-- The predominated vertex set `D' = D ∩ V(G')` on `atomicCoreVerts G D`. -/
def atomicCorePredom (G : SimpleGraph V) (D : Set V) : Set (atomicCoreVerts G D) :=
  {x | x.1 ∈ D}

@[simp, grind =] theorem mem_atomicCorePredom_iff {G : SimpleGraph V} {D : Set V}
    {x : atomicCoreVerts G D} :
    x ∈ atomicCorePredom G D ↔ x.1 ∈ D := by
  change x ∈ {y : atomicCoreVerts G D | y.1 ∈ D} ↔ _
  rfl

/-- The atomic core of `(G, D)` embedded directly as a subgraph of `G`. -/
def atomicCoreSubgraph (G : SimpleGraph V) (D : Set V) : G.Subgraph where
  verts := atomicCoreVerts G D
  Adj u v := (G.deleteEdges {e : Sym2 V | ∀ x ∈ e, x ∈ D}).Adj u v
  adj_sub h := (SimpleGraph.deleteEdges_adj.mp h).1
  edge_vert h := by
    rw [mem_atomicCoreVerts_iff]
    rintro ⟨_, hIso⟩
    exact hIso _ h
  symm := ⟨fun _ _ h ↦ h.symm⟩

@[simp] theorem mem_atomicCoreSubgraph_verts_iff (G : SimpleGraph V) (D : Set V) (v : V) :
    v ∈ (atomicCoreSubgraph G D).verts ↔ v ∈ atomicCoreVerts G D := by
  change v ∈ atomicCoreVerts G D ↔ _
  rfl

@[simp, grind =] theorem atomicCoreSubgraph_adj {G : SimpleGraph V} {D : Set V} {u v : V} :
    (atomicCoreSubgraph G D).Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ D ∧ v ∈ D) := by
  change (G.deleteEdges {e : Sym2 V | ∀ x ∈ e, x ∈ D}).Adj u v ↔ _
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ not_congr ⟨fun hAll ↦ ⟨hAll u (Sym2.mem_mk_left _ _),
    hAll v (Sym2.mem_mk_right _ _)⟩, fun ⟨hu, hv⟩ z hz ↦ ?_⟩
  exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)

/-- Canonical graph isomorphism between `(atomicCoreSubgraph G D).coe` and `atomicCoreGraph G D`. -/
def atomicCoreSubgraphIso (G : SimpleGraph V) (D : Set V) :
    (atomicCoreSubgraph G D).coe ≃g atomicCoreGraph G D where
  toFun x := ⟨x.1, (mem_atomicCoreSubgraph_verts_iff G D x.1).mp x.2⟩
  invFun x := ⟨x.1, (mem_atomicCoreSubgraph_verts_iff G D x.1).mpr x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.Subgraph.coe_adj, atomicCoreSubgraph_adj, atomicCoreGraph_adj]

@[simp] theorem atomicCoreSubgraphIso_apply_val (G : SimpleGraph V) (D : Set V)
    (x : (atomicCoreSubgraph G D).verts) : (atomicCoreSubgraphIso G D x).1 = x.1 := by
  change ((⟨x.1, (mem_atomicCoreSubgraph_verts_iff G D x.1).mp x.2⟩ :
    atomicCoreVerts G D)).1 = x.1
  rfl

@[simp] theorem atomicCoreSubgraphIso_symm_apply_val (G : SimpleGraph V) (D : Set V)
    (x : atomicCoreVerts G D) : ((atomicCoreSubgraphIso G D).symm x).1 = x.1 := by
  change ((⟨x.1, (mem_atomicCoreSubgraph_verts_iff G D x.1).mpr x.2⟩ :
    (atomicCoreSubgraph G D).verts)).1 = x.1
  rfl

/-- Every non-predominated vertex `v ∉ D` retains its full `G`-neighborhood in
`atomicCoreSubgraph G D`. -/
theorem atomicCoreSubgraph_neighborSet_eq_of_notMem {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∉ D) : (atomicCoreSubgraph G D).neighborSet v = G.neighborSet v := by
  ext w
  simp [SimpleGraph.Subgraph.mem_neighborSet, hv]

/-- On a finite graph `G`, `(atomicCoreGraph G D, atomicCorePredom G D)` is atomic MBD critical if
and only if `(G, D)` is MBD critical. -/
theorem isAtomicMBDCritical_atomicCoreGraph_iff [Finite V] {G : SimpleGraph V} {D : Set V} :
    IsAtomicMBDCritical (atomicCoreGraph G D) (atomicCorePredom G D) ↔ IsMBDCritical G D := by
  let S : Set (Sym2 V) := {e : Sym2 V | ∀ x ∈ e, x ∈ D}
  let G₁ : SimpleGraph V := G.deleteEdges S
  let U₀ : Set V := {v : V | v ∈ D ∧ G₁.IsIsolated v}
  have hCoreEq : IsMBDCritical (atomicCoreGraph G D) (atomicCorePredom G D) ↔
      IsMBDCritical G D := by
    have hVeq : ∀ v, v ∈ U₀ᶜ ↔ v ∈ atomicCoreVerts G D := fun v ↦ by
      simp [mem_atomicCoreVerts_iff, U₀, G₁, S]
    let eCore : G₁.induce U₀ᶜ ≃g atomicCoreGraph G D :=
      { toFun := fun x ↦ ⟨x.1, (hVeq x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (hVeq x.1).mpr x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by
          intro a b
          change (atomicCoreGraph G D).Adj ⟨a.1, (hVeq a.1).mp a.2⟩ ⟨b.1, (hVeq b.1).mp b.2⟩ ↔
            (G₁.induce U₀ᶜ).Adj a b
          simp only [atomicCoreGraph_adj, SimpleGraph.induce_adj, G₁, SimpleGraph.deleteEdges_adj,
            S, Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ not_congr ⟨fun ⟨ha, hb⟩ z hz ↦ ?_, fun hAll ↦ ?_⟩
          · exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)
          · exact ⟨hAll a.1 (Sym2.mem_mk_left _ _), hAll b.1 (Sym2.mem_mk_right _ _)⟩ }
    have hImgD : eCore '' {x : (U₀ᶜ : Set V) | x.1 ∈ D} = atomicCorePredom G D := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, mem_atomicCorePredom_iff]
      refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hx ↦ ⟨⟨x.1, (hVeq x.1).mpr x.2⟩, hx, Subtype.ext rfl⟩⟩
      have hVal : (eCore y).1 = y.1 := rfl
      rw [← hEq, hVal]
      exact hy
    have hIsoCrit := isMBDCritical_iso_iff eCore {x : (U₀ᶜ : Set V) | x.1 ∈ D}
    rw [hImgD, isMBDCritical_induce_compl_iff (fun _ (h : _ ∈ U₀) ↦ h.1)
      (fun _ (h : _ ∈ U₀) ↦ h.2)] at hIsoCrit
    rw [hIsoCrit]
    exact isMBDCritical_deleteEdges_iff (fun _ he ↦ he)
  rw [isAtomicMBDCritical_iff, hCoreEq]
  refine ⟨fun h ↦ h.1, fun hCrit ↦ ⟨hCrit, ?_, ?_⟩⟩
  · rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy _ hadj
    exact (atomicCoreGraph_adj.mp hadj).2 ⟨hx, hy⟩
  · intro x hx hIso
    have hNotIso₁ : ¬ G₁.IsIsolated x.1 :=
      fun hIso₁ ↦ (mem_atomicCoreVerts_iff.mp x.2) ⟨hx, hIso₁⟩
    obtain ⟨w, hadj₁⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr hNotIso₁
    have hwCore : w ∈ atomicCoreVerts G D :=
      mem_atomicCoreVerts_iff.mpr fun ⟨_, hIsoW⟩ ↦
        (graph_isIsolated_iff.mp hIsoW) x.1 hadj₁.symm
    have hadjCore : (atomicCoreGraph G D).Adj x ⟨w, hwCore⟩ := by
      rw [atomicCoreGraph_adj]
      have hAdj := SimpleGraph.deleteEdges_adj.mp hadj₁
      refine ⟨hAdj.1, fun ⟨hxD, hwD⟩ ↦ hAdj.2 fun z hz ↦ ?_⟩
      exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ hxD) (fun h ↦ h ▸ hwD)
    exact (graph_isIsolated_iff.mp hIso) ⟨w, hwCore⟩ hadjCore

/-- Reducing any finite MBD critical graph `(G, D)` by deleting edges inside `D` and removing
isolated predominated vertices yields a connected atomic MBD critical graph `(G', D')` whose
vertices lie in a single connected component of `G` and preserve degrees at all `v ∉ D`. -/
theorem isAtomicMBDCritical_atomicCoreGraph [Finite V] {G : SimpleGraph V} {D : Set V}
    (hCrit : IsMBDCritical G D) :
    IsAtomicMBDCritical (atomicCoreGraph G D) (atomicCorePredom G D) ∧
      (atomicCoreGraph G D).Connected ∧
      (∀ x y : atomicCoreVerts G D, G.Reachable x.1 y.1) ∧
      ∀ v : atomicCoreVerts G D, v.1 ∉ D →
        (G.neighborSet v.1).ncard = ((atomicCoreGraph G D).neighborSet v).ncard := by
  have hAtom : IsAtomicMBDCritical (atomicCoreGraph G D) (atomicCorePredom G D) :=
    isAtomicMBDCritical_atomicCoreGraph_iff.mpr hCrit
  have hConn : (atomicCoreGraph G D).Connected := hAtom.connected
  refine ⟨hAtom, hConn, fun x y ↦ ?_, fun v hv ↦ ?_⟩
  · let hom : atomicCoreGraph G D →g G :=
      { toFun := Subtype.val
        map_rel' := fun h ↦ (atomicCoreGraph_adj.mp h).1 }
    exact (hConn.preconnected x y).map hom
  · have hImg : Subtype.val '' (atomicCoreGraph G D).neighborSet v = G.neighborSet v.1 := by
      ext w
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, atomicCoreGraph_adj]
      constructor
      · rintro ⟨u, ⟨hadj, _⟩, rfl⟩
        exact hadj
      · intro hadj
        have hwCore : w ∈ atomicCoreVerts G D := by
          rw [atomicCoreVerts_eq_biUnion_closedNeighborSet]
          exact Set.mem_biUnion hv ((G.mem_closedNeighborSet v.1 w).mpr (Or.inr hadj))
        exact ⟨⟨w, hwCore⟩, ⟨hadj, fun h ↦ hv h.1⟩, rfl⟩
    rw [← hImg, Set.ncard_image_of_injective _ Subtype.val_injective]

end MBDCriticalGraphs

end Papers.arxiv_2503_11907

