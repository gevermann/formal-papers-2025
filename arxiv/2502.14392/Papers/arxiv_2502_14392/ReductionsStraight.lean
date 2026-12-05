module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Esson, Eleftherios Kastis, Bernd
   Schulze, "Orientation-Reversing Crystallographic Rigidity", arXiv:2502.14392,
   https://arxiv.org/abs/2502.14392, DOI: https://doi.org/10.1007/s00454-026-00873-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14392.Blockers

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group

/-!
# Extension Soundness and Straightforward Reductions

This module formalizes:
1. **Extension soundness**: gained $0$-extensions, $1$-extensions, and loop-$1$-extensions
   preserve `Graph.GainGraph.IsSplitTight` (and hence crystallographic tightness `IsWallpaperTight`
   and `IsPmTight`), so every gain multigraph constructible from $K_1^1$ is tight.
2. **Straightforward reductions**:
   * Gained $0$-reductions at any vertex of degree $2$ on at least $2$ vertices;
   * Gained loop-$1$-reductions at any vertex of degree $3$ incident to a loop;
   * Gained $1$-reductions at any loopless vertex of degree $3$ with $1$ neighbour (a triple of
     parallel incident edges).

## Main declarations

* `IsGainedZeroExtAt.isSplitTight`, `IsGainedZeroExt.isSplitTight`,
  `IsGainedLoopOneExtAtWith.isSplitTight`, `IsGainedLoopOneExtWith.isSplitTight`,
  `IsGainedOneExtAt.isSplitTight`, `IsGainedOneExt.isSplitTight`,
  `IsGainedExtStep.isSplitTight`, `IsConstructibleFromK11With.isSplitTight`,
  `IsConstructibleFromK11.isWallpaperTight`.
* `IsGainedZeroRedAt.isSplitTight`, `exists_isGainedZeroRedAt_of_degree_two`,
  `IsGainedZeroRedAt.isPmTight`, `exists_isGainedZeroRedAt_isPmTight_of_degree_two`.
* `IsGainedLoopOneRedAtWith.isSplitTight`,
  `exists_isGainedLoopOneRedAtWith_of_degree_three_loop`,
  `IsGainedLoopOneRedAtWith.isPmTight`,
  `exists_isGainedLoopOneRedAtWith_isPmTight_of_degree_three_loop`.
* `exists_isGainedOneRedAt_of_degree_three_one_neighbour`,
  `exists_isGainedOneRedAt_isPmTight_of_degree_three_one_neighbour`.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Section `\ref{ReflectiveReductions}` opening and
  Theorem `\ref{Induction}` forward direction (lines 521, 1044), Subsection
  `\ref{SubsubsectStraightforward}` Proposition `\ref{Degree2}`, Proposition `\ref{Degree3Loop}`,
  and Proposition `\ref{Degree3Neighbour1}` (lines 547–572).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open Set
open scoped Graph

/-! ### Internal helpers on balanced small subgraphs and vertex deletion -/

section Helpers

private lemma restrictSubgraph_deleteVertex {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) {H : Graph α β}
    (hH : H ≤ (M.deleteVertex v₀).graph) :
    (M.deleteVertex v₀).restrictSubgraph hH =
      M.restrictSubgraph (hH.trans Graph.deleteVerts_le) :=
  M.restrictSubgraph_restrictSubgraph Graph.deleteVerts_le hH

private lemma restrictSubgraph_deleteEdge {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (e : β) {H : Graph α β}
    (hH : H ≤ (M.deleteEdge e).graph) :
    (M.deleteEdge e).restrictSubgraph hH =
      M.restrictSubgraph (hH.trans Graph.deleteEdges_le) :=
  M.restrictSubgraph_restrictSubgraph Graph.deleteEdges_le hH

private lemma isHomBalanced_of_gainGraph_eq {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    {M₁ M₂ : Graph.GainGraph α β Γ} (hEq : M₁ = M₂) {H : Graph α β}
    (h₁ : H ≤ M₁.graph) (h₂ : H ≤ M₂.graph) (f : Γ →* Δ) :
    (M₁.restrictSubgraph h₁).IsHomBalanced f ↔ (M₂.restrictSubgraph h₂).IsHomBalanced f := by
  subst hEq; rfl

private lemma gain_tail_head_of_gainGraph_eq {α β Γ : Type*} [Group Γ]
    {M₁ M₂ : Graph.GainGraph α β Γ} (hEq : M₁ = M₂) {f : β}
    (h₁ : f ∈ E(M₁.graph)) (h₂ : f ∈ E(M₂.graph)) :
    M₁.gain ⟨f, h₁⟩ = M₂.gain ⟨f, h₂⟩ ∧
      ((M₁.orient.tail ⟨f, h₁⟩ : α) = (M₂.orient.tail ⟨f, h₂⟩ : α)) ∧
      ((M₁.orient.head ⟨f, h₁⟩ : α) = (M₂.orient.head ⟨f, h₂⟩ : α)) := by
  subst hEq; exact ⟨rfl, rfl, rfl⟩

/-- Every balanced `GainGraph` has no loops and no parallel edges, so on `≤ 2` vertices with at
least one edge it has `2` vertices and `1` edge, satisfying `|E| + 3 ≤ 2 * |V|`. -/
private lemma ncard_edgeSet_add_three_le_of_isBalanced_of_le_two {α β Γ : Type*} [Group Γ]
    {N : Graph.GainGraph α β Γ} (hVfin : V(N.graph).Finite) (hEfin : E(N.graph).Finite)
    (hbal : N.IsBalanced) (hEne : E(N.graph).Nonempty) (hVle : V(N.graph).ncard ≤ 2) :
    E(N.graph).ncard + 3 ≤ 2 * V(N.graph).ncard := by
  obtain ⟨η, hη⟩ := N.isBalanced_iff_exists_potential.mp hbal
  have hno_loop : ∀ e : E(N.graph), N.orient.tail e ≠ N.orient.head e := fun e ht ↦ by
    have hg := hη e
    rw [ht, mul_inv_cancel] at hg
    exact N.gain_ne_one_of_isLoop e ht hg
  obtain ⟨e₀, he₀⟩ := hEne
  let d₀ : E(N.graph) := ⟨e₀, he₀⟩
  have hne_ends : (N.orient.tail d₀).1 ≠ (N.orient.head d₀).1 :=
    fun h ↦ hno_loop d₀ (Subtype.ext h)
  have hV2 : V(N.graph).ncard = 2 := by
    have hsub : ({(N.orient.tail d₀).1, (N.orient.head d₀).1} : Set α) ⊆ V(N.graph) :=
      pair_subset (N.orient.tail d₀).2 (N.orient.head d₀).2
    have hge : 2 ≤ V(N.graph).ncard := by
      simpa [ncard_pair hne_ends] using ncard_le_ncard hsub hVfin
    omega
  obtain ⟨u, v, _, hVK⟩ := ncard_eq_two.mp hV2
  have hlink_all : ∀ e : E(N.graph), N.graph.IsLink e.1 u v := fun e ↦ by
    have ht : (N.orient.tail e).1 ∈ ({u, v} : Set α) := hVK ▸ (N.orient.tail e).2
    have hh : (N.orient.head e).1 ∈ ({u, v} : Set α) := hVK ▸ (N.orient.head e).2
    have hne_e : (N.orient.tail e).1 ≠ (N.orient.head e).1 :=
      fun h ↦ hno_loop e (Subtype.ext h)
    have hl := N.orient.isLink e
    rcases mem_insert_iff.mp ht with ht_u | ht_v <;>
      rcases mem_insert_iff.mp hh with hh_u | hh_v
    · exact (hne_e (ht_u.trans hh_u.symm)).elim
    · rw [mem_singleton_iff] at hh_v; rwa [ht_u, hh_v] at hl
    · rw [mem_singleton_iff] at ht_v; rw [ht_v, hh_u] at hl; exact hl.symm
    · rw [mem_singleton_iff] at ht_v hh_v; exact (hne_e (ht_v.trans hh_v.symm)).elim
  have hsub_edge : ∀ e₁ e₂ : E(N.graph), e₁ = e₂ := fun e₁ e₂ ↦ by
    rcases (N.orient.isLink e₁).eq_and_eq_or_eq_and_eq (hlink_all e₁) with
        ⟨ht₁, hh₁⟩ | ⟨ht₁, hh₁⟩ <;>
      rcases (N.orient.isLink e₂).eq_and_eq_or_eq_and_eq (hlink_all e₂) with
        ⟨ht₂, hh₂⟩ | ⟨ht₂, hh₂⟩
    · have ht : N.orient.tail e₁ = N.orient.tail e₂ := Subtype.ext (ht₁.trans ht₂.symm)
      have hh : N.orient.head e₁ = N.orient.head e₂ := Subtype.ext (hh₁.trans hh₂.symm)
      exact N.eq_of_same_orient_gain_eq e₁ e₂ ht hh (by rw [hη e₁, hη e₂, ht, hh])
    · have ht : N.orient.tail e₁ = N.orient.head e₂ := Subtype.ext (ht₁.trans hh₂.symm)
      have hh : N.orient.head e₁ = N.orient.tail e₂ := Subtype.ext (hh₁.trans ht₂.symm)
      exact N.eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh (by rw [hη e₁, hη e₂, ht, hh]; group)
    · have ht : N.orient.tail e₁ = N.orient.head e₂ := Subtype.ext (ht₁.trans hh₂.symm)
      have hh : N.orient.head e₁ = N.orient.tail e₂ := Subtype.ext (hh₁.trans ht₂.symm)
      exact N.eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh (by rw [hη e₁, hη e₂, ht, hh]; group)
    · have ht : N.orient.tail e₁ = N.orient.tail e₂ := Subtype.ext (ht₁.trans ht₂.symm)
      have hh : N.orient.head e₁ = N.orient.head e₂ := Subtype.ext (hh₁.trans hh₂.symm)
      exact N.eq_of_same_orient_gain_eq e₁ e₂ ht hh (by rw [hη e₁, hη e₂, ht, hh])
  have hE1 : E(N.graph).ncard ≤ 1 := by
    rw [ncard_le_one_iff hEfin]
    intro a b ha hb
    exact congrArg Subtype.val (hsub_edge ⟨a, ha⟩ ⟨b, hb⟩)
  omega

private lemma incidenceSet_mono_le {α β : Type*} {K G : Graph α β} (hKG : K ≤ G) (v : α) :
    K.incidenceSet v ⊆ G.incidenceSet v := by
  intro e he
  rw [Graph.mem_incidenceSet] at he ⊢
  obtain ⟨w, hw⟩ := he
  exact ⟨w, hw.mono hKG⟩

private lemma finite_of_deleteVerts {α β : Type*} {G : Graph α β} {v₀ : α}
    (hV₀ : V(G.deleteVerts {v₀}).Finite) (hE₀ : E(G.deleteVerts {v₀}).Finite)
    (hinc : (G.incidenceSet v₀).Finite) :
    V(G).Finite ∧ E(G).Finite := by
  refine ⟨(hV₀.insert v₀).subset fun x hx ↦ ?_, (hE₀.union hinc).subset fun e he ↦ ?_⟩
  · rcases eq_or_ne x v₀ with rfl | hxv
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (by
        rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
        exact ⟨hx, hxv⟩)
  · by_cases hinc_e : G.Inc e v₀
    · exact Or.inr hinc_e
    · refine Or.inl ?_
      rw [Graph.edgeSet_deleteVerts, mem_ofPred_eq]
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      exact ⟨x, y, hxy, by
        rw [mem_singleton_iff]; rintro rfl; exact hinc_e hxy.inc_left, by
        rw [mem_singleton_iff]; rintro rfl; exact hinc_e hxy.inc_right⟩

/-- Common vertex/edge cardinality and nonemptiness facts for `K.deleteVerts {v₀}` when `K ≤ G`
has at least one edge and no loop at `v₀` in `K`. -/
private lemma deleteVerts_subgraph_props {α β : Type*} {G K : Graph α β} {v₀ : α} {m : ℕ}
    (hVfin : V(G).Finite) (hEfin : E(G).Finite) (hKG : K ≤ G)
    (hEK : E(K).Nonempty) (hv₀K : v₀ ∈ V(K)) (hinc_le : K.incidenceCount v₀ ≤ m)
    (hno_loopK : ∀ f ∈ E(K), ¬ K.IsLoopAt f v₀) :
    V(K.deleteVerts {v₀}).ncard + 1 = V(K).ncard ∧
      E(K).ncard ≤ E(K.deleteVerts {v₀}).ncard + m ∧
      1 ≤ V(K.deleteVerts {v₀}).ncard ∧
      K.deleteVerts {v₀} ≤ G.deleteVerts {v₀} := by
  have hVKfin := hVfin.subset hKG.vertexSet_mono
  have hEKfin := hEfin.subset hKG.edgeSet_mono
  have hK₀_le : K.deleteVerts {v₀} ≤ G.deleteVerts {v₀} :=
    le_deleteVerts_singleton_of_notMem (Graph.deleteVerts_le.trans hKG) (by
      rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]; tauto)
  have hVK := Graph.ncard_vertexSet_deleteVerts_singleton hv₀K hVKfin
  have hEK_cnt := K.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hEKfin
  have hVK₀_pos : 0 < V(K.deleteVerts {v₀}).ncard := by
    rw [ncard_pos (hVKfin.subset Graph.deleteVerts_le.vertexSet_mono)]
    obtain ⟨f, hfK⟩ := hEK
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet hfK
    by_cases hxv : x = v₀
    · refine ⟨y, ?_⟩
      rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
      refine ⟨hxy.right_mem, fun hyv ↦ ?_⟩
      rw [hxv, hyv] at hxy
      exact hno_loopK f hfK hxy
    · refine ⟨x, ?_⟩
      rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
      exact ⟨hxy.left_mem, hxv⟩
  exact ⟨hVK, by omega, hVK₀_pos, hK₀_le⟩

private lemma isHomBalanced_deleteVertex_of_sub {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    {M' : Graph.GainGraph α β Γ} {v₀ : α} {K S : Graph α β}
    (hKM' : K ≤ M'.graph) (hSK : S ≤ K) (hSdel : S ≤ (M'.deleteVertex v₀).graph)
    (f : Γ →* Δ) (hbal : (M'.restrictSubgraph hKM').IsHomBalanced f) :
    ((M'.deleteVertex v₀).restrictSubgraph hSdel).IsHomBalanced f := by
  rw [restrictSubgraph_deleteVertex M' v₀ hSdel]
  have hEq : M'.restrictSubgraph (hSdel.trans Graph.deleteVerts_le) =
      (M'.restrictSubgraph hKM').restrictSubgraph hSK :=
    (M'.restrictSubgraph_restrictSubgraph hKM' hSK).symm
  rw [hEq]
  exact hbal.restrictSubgraph hSK

private lemma isBalanced_deleteVertex_of_sub {α β Γ : Type*} [Group Γ]
    {M' : Graph.GainGraph α β Γ} {v₀ : α} {K S : Graph α β}
    (hKM' : K ≤ M'.graph) (hSK : S ≤ K) (hSdel : S ≤ (M'.deleteVertex v₀).graph)
    (hbal : (M'.restrictSubgraph hKM').IsBalanced) :
    ((M'.deleteVertex v₀).restrictSubgraph hSdel).IsBalanced := by
  rw [restrictSubgraph_deleteVertex M' v₀ hSdel]
  have hEq : M'.restrictSubgraph (hSdel.trans Graph.deleteVerts_le) =
      (M'.restrictSubgraph hKM').restrictSubgraph hSK :=
    (M'.restrictSubgraph_restrictSubgraph hKM' hSK).symm
  rw [hEq]
  exact hbal.restrictSubgraph hSK

/-- Reduce `M'.IsSplitTight χ` to per-subgraph edge-count bounds on nonempty-edge subgraphs. -/
private lemma isSplitTight_of_forall_nonempty_subgraph {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M' : Graph.GainGraph α β Γ}
    (hVfin : V(M'.graph).Finite) (hEfin : E(M'.graph).Finite)
    (hcnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard)
    (h21 : ∀ ⦃K : Graph α β⦄, K ≤ M'.graph → E(K).Nonempty →
      E(K).ncard + 1 ≤ 2 * V(K).ncard)
    (h22 : ∀ ⦃K : Graph α β⦄ (hKM' : K ≤ M'.graph), E(K).Nonempty →
      (M'.restrictSubgraph hKM').IsHomBalanced χ → E(K).ncard + 2 ≤ 2 * V(K).ncard)
    (h23 : ∀ ⦃K : Graph α β⦄ (hKM' : K ≤ M'.graph), E(K).Nonempty →
      (M'.restrictSubgraph hKM').IsBalanced → E(K).ncard + 3 ≤ 2 * V(K).ncard) :
    M'.IsSplitTight χ := by
  rw [Graph.GainGraph.isSplitTight_iff]
  refine ⟨Graph.isKLTight_iff.mpr
    ⟨(Graph.isKLSparse_iff_forall_subgraph hVfin hEfin).mpr fun K hK hE ↦ h21 hK hE, hcnt⟩,
    fun H hHM' hbal ↦ ?_, fun H hHM' hbal ↦ ?_⟩
  · rw [Graph.isKLSparse_iff_forall_subgraph (hVfin.subset hHM'.vertexSet_mono)
      (hEfin.subset hHM'.edgeSet_mono)]
    intro K hKH hEK
    refine h22 (hKH.trans hHM') hEK ?_
    rw [← M'.restrictSubgraph_restrictSubgraph hHM' hKH]
    exact hbal.restrictSubgraph hKH
  · rw [Graph.isKLSparse_iff_forall_subgraph (hVfin.subset hHM'.vertexSet_mono)
      (hEfin.subset hHM'.edgeSet_mono)]
    intro K hKH hEK
    refine h23 (hKH.trans hHM') hEK ?_
    rw [← M'.restrictSubgraph_restrictSubgraph hHM' hKH]
    exact hbal.restrictSubgraph hKH

private lemma potential_outwardGain_eq {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    (M' : Graph.GainGraph α β Γ) (f : Γ →* Δ) {K : Graph α β} (hKM' : K ≤ M'.graph)
    {v₀ w : α} (hv₀K : v₀ ∈ V(K)) (hwK : w ∈ V(K)) (hvw : v₀ ≠ w)
    {e : E(M'.graph)} (hl : M'.graph.IsLink e.1 v₀ w) (heK : e.1 ∈ E(K))
    (η : V((M'.restrictSubgraph hKM').graph) → Δ)
    (hη : ∀ d : E((M'.restrictSubgraph hKM').graph),
      f ((M'.restrictSubgraph hKM').gain d) =
        η ((M'.restrictSubgraph hKM').orient.tail d) *
          (η ((M'.restrictSubgraph hKM').orient.head d))⁻¹) :
    f (M'.outwardGain v₀ e) = η ⟨v₀, hv₀K⟩ * (η ⟨w, hwK⟩)⁻¹ := by
  let eK : E((M'.restrictSubgraph hKM').graph) := ⟨e.1, heK⟩
  have he_eq : Set.inclusion hKM'.edgeSet_mono eK = e := Subtype.ext rfl
  have hd := hη eK
  rw [M'.restrictSubgraph_gain hKM' eK, he_eq] at hd
  have ht_coe : ((M'.restrictSubgraph hKM').orient.tail eK : α) = (M'.orient.tail e).1 :=
    M'.coe_restrictSubgraph_tail hKM' eK
  have hh_coe : ((M'.restrictSubgraph hKM').orient.head eK : α) = (M'.orient.head e).1 :=
    M'.coe_restrictSubgraph_head hKM' eK
  rcases (M'.orient.isLink e).eq_and_eq_or_eq_and_eq hl with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have ht_s : (M'.restrictSubgraph hKM').orient.tail eK = ⟨v₀, hv₀K⟩ :=
      Subtype.ext (ht_coe.trans ht)
    have hh_s : (M'.restrictSubgraph hKM').orient.head eK = ⟨w, hwK⟩ :=
      Subtype.ext (hh_coe.trans hh)
    rw [M'.outwardGain_of_tail_eq ht, hd, ht_s, hh_s]
  · have ht_ne : (M'.orient.tail e).1 ≠ v₀ := ht ▸ hvw.symm
    have ht_s : (M'.restrictSubgraph hKM').orient.tail eK = ⟨w, hwK⟩ :=
      Subtype.ext (ht_coe.trans ht)
    have hh_s : (M'.restrictSubgraph hKM').orient.head eK = ⟨v₀, hv₀K⟩ :=
      Subtype.ext (hh_coe.trans hh)
    rw [M'.outwardGain_of_tail_ne ht_ne, map_inv, hd, ht_s, hh_s]
    group

private lemma old_homBal_of_deleteEdge_eq {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    {M M' : Graph.GainGraph α β Γ} {v₀ : α} {e : E(M.graph)}
    (hdel : M'.deleteVertex v₀ = M.deleteEdge e.1) (f : Γ →* Δ)
    {K S : Graph α β} (hKM' : K ≤ M'.graph) (hSK : S ≤ K)
    (hSdel : S ≤ M'.graph.deleteVerts {v₀})
    (hbal : (M'.restrictSubgraph hKM').IsHomBalanced f) :
    ∃ hSM : S ≤ M.graph, (M.restrictSubgraph hSM).IsHomBalanced f := by
  have hS_dv : S ≤ (M'.deleteVertex v₀).graph := hSdel
  have hGdel_eq : M'.graph.deleteVerts {v₀} = M.graph.deleteEdges {e.1} :=
    congrArg Graph.GainGraph.graph hdel
  have hS_de0 : S ≤ M.graph.deleteEdges {e.1} := hGdel_eq ▸ hSdel
  have hS_de : S ≤ (M.deleteEdge e.1).graph := hS_de0
  have h₁ := isHomBalanced_deleteVertex_of_sub hKM' hSK hS_dv f hbal
  have h₂ := (isHomBalanced_of_gainGraph_eq hdel hS_dv hS_de f).mp h₁
  rw [restrictSubgraph_deleteEdge M e.1 hS_de] at h₂
  exact ⟨hS_de.trans Graph.deleteEdges_le, h₂⟩

private lemma step_all3_of_oneExt {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    {M M' : Graph.GainGraph α β Γ} {v₀ : α} (hv₀M : v₀ ∉ V(M.graph))
    {e : E(M.graph)} {e₁ e₂ e₃ : E(M'.graph)}
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hdel : M'.deleteVertex v₀ = M.deleteEdge e.1)
    (hinc : M'.graph.incidenceSet v₀ = {e₁.1, e₂.1, e₃.1})
    (hl₁ : M'.graph.IsLink e₁.1 v₀ (M.orient.tail e).1)
    (hl₂ : M'.graph.IsLink e₂.1 v₀ (M.orient.head e).1)
    (hgain : (M'.outwardGain v₀ e₁)⁻¹ * M'.outwardGain v₀ e₂ = M.gain e)
    (hVfin : V(M'.graph).Finite) (hEfin : E(M'.graph).Finite)
    {K : Graph α β} (hKM' : K ≤ M'.graph) (hv₀K : v₀ ∈ V(K))
    (hinc3 : K.incidenceCount v₀ = 3) (f : Γ →* Δ) :
    ∃ (K_M : Graph α β) (hK_M : K_M ≤ M.graph),
      E(K_M).Nonempty ∧
      V(K_M).ncard + 1 = V(K).ncard ∧
      E(K).ncard = E(K_M).ncard + 2 ∧
      ((M'.restrictSubgraph hKM').IsHomBalanced f →
        (M.restrictSubgraph hK_M).IsHomBalanced f) := by
  have hv₁_ne : v₀ ≠ (M.orient.tail e).1 := fun h ↦ hv₀M (h ▸ (M.orient.tail e).2)
  have hv₂_ne : v₀ ≠ (M.orient.head e).1 := fun h ↦ hv₀M (h ▸ (M.orient.head e).2)
  have hGdel_eq : M'.graph.deleteVerts {v₀} = M.graph.deleteEdges {e.1} :=
    congrArg Graph.GainGraph.graph hdel
  have hinc_cnt : M'.graph.incidenceCount v₀ = 3 := by
    rw [Graph.incidenceCount_def, hinc,
      ncard_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr h12, Subtype.coe_ne_coe.mpr h13])
        (toFinite _),
      ncard_pair (Subtype.coe_ne_coe.mpr h23)]
  have hVKfin := hVfin.subset hKM'.vertexSet_mono
  have hEKfin := hEfin.subset hKM'.edgeSet_mono
  have hK₀_del : K.deleteVerts {v₀} ≤ M'.graph.deleteVerts {v₀} :=
    le_deleteVerts_singleton_of_notMem (Graph.deleteVerts_le.trans hKM') (by
      rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]; tauto)
  have hK₀_Me : K.deleteVerts {v₀} ≤ M.graph.deleteEdges {e.1} := hGdel_eq ▸ hK₀_del
  have hK₀M : K.deleteVerts {v₀} ≤ M.graph := hK₀_Me.trans Graph.deleteEdges_le
  have he_notK₀ : e.1 ∉ E(K.deleteVerts {v₀}) := fun hmem ↦ by
    have hm := hK₀_Me.edgeSet_mono hmem
    rw [Graph.edgeSet_deleteEdges, mem_sdiff, mem_singleton_iff] at hm
    exact hm.2 rfl
  have hincK_eq : K.incidenceSet v₀ = {e₁.1, e₂.1, e₃.1} := by
    rw [← hinc]
    refine eq_of_subset_of_ncard_le (incidenceSet_mono_le hKM' v₀) ?_ (hinc ▸ toFinite _)
    rw [← Graph.incidenceCount_def, ← Graph.incidenceCount_def, hinc3, hinc_cnt]
  have he₁K : e₁.1 ∈ E(K) := K.incidenceSet_subset_edgeSet v₀ (hincK_eq ▸ mem_insert _ _)
  have he₂K : e₂.1 ∈ E(K) :=
    K.incidenceSet_subset_edgeSet v₀ (hincK_eq ▸ mem_insert_of_mem _ (mem_insert _ _))
  have htail_mem : (M.orient.tail e).1 ∈ V(K.deleteVerts {v₀}) := by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    exact ⟨((hKM'.isLink_iff he₁K).mpr hl₁).right_mem, hv₁_ne.symm⟩
  have hhead_mem : (M.orient.head e).1 ∈ V(K.deleteVerts {v₀}) := by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    exact ⟨((hKM'.isLink_iff he₂K).mpr hl₂).right_mem, hv₂_ne.symm⟩
  let K_M : Graph α β := (M.graph.induce V(K.deleteVerts {v₀})).restrict
    (insert e.1 E(K.deleteVerts {v₀}))
  have hK_M : K_M ≤ M.graph := Graph.restrict_le.trans (M.graph.induce_le hK₀M.vertexSet_mono)
  have hEK_M : E(K_M) = insert e.1 E(K.deleteVerts {v₀}) := by
    refine Subset.antisymm (by simp [K_M]) fun f' hf' ↦ ?_
    simp only [K_M, Graph.edgeSet_restrict, Graph.edgeSet_induce, mem_inter_iff, mem_ofPred_eq]
    refine ⟨?_, hf'⟩
    rcases mem_insert_iff.mp hf' with rfl | hf₀
    · exact ⟨(M.orient.tail e).1, (M.orient.head e).1, M.orient.isLink e, htail_mem, hhead_mem⟩
    · obtain ⟨x, y, hxy⟩ := (K.deleteVerts {v₀}).exists_isLink_of_mem_edgeSet hf₀
      exact ⟨x, y, hxy.mono hK₀M, hxy.left_mem, hxy.right_mem⟩
  have hVK := Graph.ncard_vertexSet_deleteVerts_singleton hv₀K hVKfin
  have hEK_cnt := K.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hEKfin
  have hEK_M_cnt : E(K_M).ncard = E(K.deleteVerts {v₀}).ncard + 1 := by
    rw [hEK_M, ncard_insert_of_notMem he_notK₀ (hEKfin.subset Graph.deleteVerts_le.edgeSet_mono)]
  refine ⟨K_M, hK_M, ⟨e.1, hEK_M ▸ mem_insert _ _⟩, hVK, by omega, fun hbal ↦ ?_⟩
  obtain ⟨η, hη⟩ := ((M'.restrictSubgraph hKM').isHomBalanced_iff_exists_potential f).mp hbal
  rw [(M.restrictSubgraph hK_M).isHomBalanced_iff_exists_potential f]
  let hdelK : K.deleteVerts {v₀} ≤ K := Graph.deleteVerts_le
  let ηM : V((M.restrictSubgraph hK_M).graph) → Δ := fun x ↦ η ⟨x.1, hdelK.vertexSet_mono x.2⟩
  refine ⟨ηM, fun d ↦ ?_⟩
  have hd_mem : d.1 ∈ insert e.1 E(K.deleteVerts {v₀}) := by rw [← hEK_M]; exact d.2
  rcases mem_insert_iff.mp hd_mem with hd_new | hd_old
  · have hd_inc : Set.inclusion hK_M.edgeSet_mono d = e := Subtype.ext hd_new
    have ht_coe : ((M.restrictSubgraph hK_M).orient.tail d : α) = (M.orient.tail e).1 := by
      rw [M.coe_restrictSubgraph_tail hK_M d]
      exact congrArg (fun z ↦ (M.orient.tail z).1) hd_inc
    have hh_coe : ((M.restrictSubgraph hK_M).orient.head d : α) = (M.orient.head e).1 := by
      rw [M.coe_restrictSubgraph_head hK_M d]
      exact congrArg (fun z ↦ (M.orient.head z).1) hd_inc
    have hout₁ := potential_outwardGain_eq M' f hKM' hv₀K
      (hdelK.vertexSet_mono htail_mem) hv₁_ne hl₁ he₁K η hη
    have hout₂ := potential_outwardGain_eq M' f hKM' hv₀K
      (hdelK.vertexSet_mono hhead_mem) hv₂_ne hl₂ he₂K η hη
    rw [M.restrictSubgraph_gain hK_M d, hd_inc, ← hgain, map_mul, map_inv, hout₁, hout₂]
    have ht_val : ηM ((M.restrictSubgraph hK_M).orient.tail d) =
        η ⟨(M.orient.tail e).1, hdelK.vertexSet_mono htail_mem⟩ :=
      congrArg η (Subtype.ext ht_coe)
    have hh_val : ηM ((M.restrictSubgraph hK_M).orient.head d) =
        η ⟨(M.orient.head e).1, hdelK.vertexSet_mono hhead_mem⟩ :=
      congrArg η (Subtype.ext hh_coe)
    rw [ht_val, hh_val]
    group
  · have hd_del1 : d.1 ∈ E((M'.deleteVertex v₀).graph) := hK₀_del.edgeSet_mono hd_old
    have hd_del2 : d.1 ∈ E((M.deleteEdge e.1).graph) := hK₀_Me.edgeSet_mono hd_old
    obtain ⟨hg_eq, ht_eq, hh_eq⟩ := gain_tail_head_of_gainGraph_eq hdel hd_del1 hd_del2
    let dK : E((M'.restrictSubgraph hKM').graph) := ⟨d.1, hdelK.edgeSet_mono hd_old⟩
    have hgain_M : (M.restrictSubgraph hK_M).gain d = (M'.restrictSubgraph hKM').gain dK := by
      rw [M.restrictSubgraph_gain hK_M d, M'.restrictSubgraph_gain hKM' dK]
      exact hg_eq.symm
    have ht_coe : ((M.restrictSubgraph hK_M).orient.tail d : α) =
        ((M'.restrictSubgraph hKM').orient.tail dK : α) := by
      rw [M.coe_restrictSubgraph_tail hK_M d, M'.coe_restrictSubgraph_tail hKM' dK]
      have h1 : (M.orient.tail ⟨d.1, hK_M.edgeSet_mono d.2⟩).1 =
          ((M.deleteEdge e.1).orient.tail ⟨d.1, hd_del2⟩ : α) :=
        (M.coe_restrictSubgraph_tail Graph.deleteEdges_le ⟨d.1, hd_del2⟩).symm
      have h2 : ((M'.deleteVertex v₀).orient.tail ⟨d.1, hd_del1⟩ : α) =
          (M'.orient.tail ⟨dK.1, hKM'.edgeSet_mono dK.2⟩).1 :=
        M'.coe_restrictSubgraph_tail Graph.deleteVerts_le ⟨d.1, hd_del1⟩
      exact h1.trans (ht_eq.symm.trans h2)
    have hh_coe : ((M.restrictSubgraph hK_M).orient.head d : α) =
        ((M'.restrictSubgraph hKM').orient.head dK : α) := by
      rw [M.coe_restrictSubgraph_head hK_M d, M'.coe_restrictSubgraph_head hKM' dK]
      have h1 : (M.orient.head ⟨d.1, hK_M.edgeSet_mono d.2⟩).1 =
          ((M.deleteEdge e.1).orient.head ⟨d.1, hd_del2⟩ : α) :=
        (M.coe_restrictSubgraph_head Graph.deleteEdges_le ⟨d.1, hd_del2⟩).symm
      have h2 : ((M'.deleteVertex v₀).orient.head ⟨d.1, hd_del1⟩ : α) =
          (M'.orient.head ⟨dK.1, hKM'.edgeSet_mono dK.2⟩).1 :=
        M'.coe_restrictSubgraph_head Graph.deleteVerts_le ⟨d.1, hd_del1⟩
      exact h1.trans (hh_eq.symm.trans h2)
    rw [hgain_M, hη dK]
    exact congrArg₂ (fun x y ↦ x * y⁻¹)
      (congrArg η (Subtype.ext ht_coe.symm)) (congrArg η (Subtype.ext hh_coe.symm))

end Helpers

/-! ### Forward extension soundness (`0`-, `loop-1`-, and `1`-extensions) -/

section ExtensionSoundness

/-- Gained $0$-extension at `v₀` preserves `Graph.GainGraph.IsSplitTight`. -/
theorem IsGainedZeroExtAt.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} {v₀ : α} (hM : M.IsSplitTight χ)
    (hext : IsGainedZeroExtAt M M' v₀) : M'.IsSplitTight χ := by
  rw [isGainedZeroExtAt_iff] at hext
  obtain ⟨hv₀, hv₀M, hdel, e₁, e₂, v₁, v₂, hne, hinc, hl₁, hl₂⟩ := hext
  have hv₁_ne : v₀ ≠ v₁.1 := fun h ↦ hv₀M (h ▸ v₁.2)
  have hv₂_ne : v₀ ≠ v₂.1 := fun h ↦ hv₀M (h ▸ v₂.2)
  have hno_loop : ∀ f ∈ E(M'.graph), ¬ M'.graph.IsLoopAt f v₀ := by
    intro f _ hfl
    have hmem : f ∈ M'.graph.incidenceSet v₀ := hfl.inc_left
    rw [hinc, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hv₁_ne (hl₁.right_unique hfl).symm
    · exact hv₂_ne (hl₂.right_unique hfl).symm
  have hM_del : (M'.deleteVertex v₀).IsSplitTight χ := hdel.symm ▸ hM
  have ⟨hVfin, hEfin⟩ := finite_of_deleteVerts
    hM_del.1.isKLSparse.finite_vertexSet hM_del.1.isKLSparse.finite_edgeSet
    (hinc ▸ toFinite _)
  have hinc_cnt : M'.graph.incidenceCount v₀ = 2 := by
    rw [Graph.incidenceCount_def, hinc, ncard_pair (Subtype.coe_ne_coe.mpr hne)]
  have hcnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard := by
    have := Graph.ncard_vertexSet_deleteVerts_singleton hv₀ hVfin
    have := M'.graph.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hEfin
    have := hM_del.1.ncard_edgeSet_add_eq
    simp only [Graph.GainGraph.deleteVertex_graph] at this
    omega
  have step_v₀ : ∀ {K : Graph α β} (hKM' : K ≤ M'.graph), E(K).Nonempty → v₀ ∈ V(K) →
      V(K.deleteVerts {v₀}).ncard + 1 = V(K).ncard ∧
        E(K).ncard ≤ E(K.deleteVerts {v₀}).ncard + 2 ∧
        1 ≤ V(K.deleteVerts {v₀}).ncard ∧
        K.deleteVerts {v₀} ≤ (M'.deleteVertex v₀).graph := fun {K} hKM' hEK hv₀K ↦ by
    have hKinc_le : K.incidenceCount v₀ ≤ 2 := by
      rw [Graph.incidenceCount_def, ← hinc_cnt, Graph.incidenceCount_def]
      exact ncard_le_ncard (incidenceSet_mono_le hKM' v₀) (hinc ▸ toFinite _)
    exact deleteVerts_subgraph_props hVfin hEfin hKM' hEK hv₀K hKinc_le
      fun f hf hfl ↦ hno_loop f (hKM'.edgeSet_mono hf) (hfl.mono hKM')
  refine isSplitTight_of_forall_nonempty_subgraph hVfin hEfin hcnt
    (fun K hKM' hEK ↦ ?_) (fun K hKM' hEK hbal ↦ ?_) (fun K hKM' hEK hbal ↦ ?_)
  · by_cases hv₀K : v₀ ∈ V(K)
    · obtain ⟨hVK, hEK_le, hVK₀_pos, hK₀_le⟩ := step_v₀ hKM' hEK hv₀K
      have hsp₀ := (hM_del.1.isKLSparse.mono_le hK₀_le).ncard_edgeSet_add_le_of_one_le
        (by omega) hVK₀_pos
      omega
    · exact (hM_del.1.isKLSparse.mono_le (le_deleteVerts_singleton_of_notMem hKM' hv₀K))
        |>.ncard_edgeSet_add_le_of_nonempty hEK
  · by_cases hv₀K : v₀ ∈ V(K)
    · obtain ⟨hVK, hEK_le, hVK₀_pos, hK₀_le⟩ := step_v₀ hKM' hEK hv₀K
      have hbal₀ := isHomBalanced_deleteVertex_of_sub hKM' Graph.deleteVerts_le hK₀_le χ hbal
      have hsp₀ := (hM_del.2.1 hK₀_le hbal₀).ncard_edgeSet_add_le_of_one_le (by omega) hVK₀_pos
      omega
    · have hK_le : K ≤ (M'.deleteVertex v₀).graph := le_deleteVerts_singleton_of_notMem hKM' hv₀K
      have hbal₀ := isHomBalanced_deleteVertex_of_sub hKM' le_rfl hK_le χ hbal
      exact (hM_del.2.1 hK_le hbal₀).ncard_edgeSet_add_le_of_nonempty hEK
  · by_cases hv₀K : v₀ ∈ V(K)
    · by_cases hVK2 : V(K).ncard ≤ 2
      · exact ncard_edgeSet_add_three_le_of_isBalanced_of_le_two
          (hVfin.subset hKM'.vertexSet_mono) (hEfin.subset hKM'.edgeSet_mono) hbal hEK hVK2
      · obtain ⟨hVK, hEK_le, _, hK₀_le⟩ := step_v₀ hKM' hEK hv₀K
        have hbal₀ := isBalanced_deleteVertex_of_sub hKM' Graph.deleteVerts_le hK₀_le hbal
        have hsp₀ := (hM_del.2.2 hK₀_le hbal₀).ncard_edgeSet_add_le_of_two_le
          (by omega) (by omega)
        omega
    · have hK_le : K ≤ (M'.deleteVertex v₀).graph := le_deleteVerts_singleton_of_notMem hKM' hv₀K
      have hbal₀ := isBalanced_deleteVertex_of_sub hKM' le_rfl hK_le hbal
      exact (hM_del.2.2 hK_le hbal₀).ncard_edgeSet_add_le_of_nonempty hEK

/-- Gained $0$-extensions preserve `Graph.GainGraph.IsSplitTight`. -/
theorem IsGainedZeroExt.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ) (hext : IsGainedZeroExt M M') :
    M'.IsSplitTight χ := by
  obtain ⟨v₀, hv₀⟩ := isGainedZeroExt_iff.mp hext
  exact hv₀.isSplitTight hM

/-- Gained loop-$1$-extension at `v₀` preserves `Graph.GainGraph.IsSplitTight`. -/
theorem IsGainedLoopOneExtAtWith.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} {v₀ : α} (hM : M.IsSplitTight χ)
    (hext : IsGainedLoopOneExtAtWith χ M M' v₀) : M'.IsSplitTight χ := by
  rw [isGainedLoopOneExtAtWith_iff] at hext
  obtain ⟨hv₀, hv₀M, hdel, l, e, v₁, hinc, hl, he, hχ⟩ := hext
  have hv₁_ne : v₀ ≠ v₁.1 := fun h ↦ hv₀M (h ▸ v₁.2)
  have hle_ne : l ≠ e := fun hEq ↦ hv₁_ne (hl.right_unique (hEq ▸ he))
  have hM_del : (M'.deleteVertex v₀).IsSplitTight χ := hdel.symm ▸ hM
  have ⟨hVfin, hEfin⟩ := finite_of_deleteVerts
    hM_del.1.isKLSparse.finite_vertexSet hM_del.1.isKLSparse.finite_edgeSet
    (hinc ▸ toFinite _)
  have hinc_cnt : M'.graph.incidenceCount v₀ = 2 := by
    rw [Graph.incidenceCount_def, hinc, ncard_pair (Subtype.coe_ne_coe.mpr hle_ne)]
  have hcnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard := by
    have := Graph.ncard_vertexSet_deleteVerts_singleton hv₀ hVfin
    have := M'.graph.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hEfin
    have := hM_del.1.ncard_edgeSet_add_eq
    simp only [Graph.GainGraph.deleteVertex_graph] at this
    omega
  have not_homBal_of_loop : ∀ {K : Graph α β} (hKM' : K ≤ M'.graph), l.1 ∈ E(K) →
      ¬ (M'.restrictSubgraph hKM').IsHomBalanced χ := by
    intro K hKM' hlK hbal
    obtain ⟨η, hη⟩ := ((M'.restrictSubgraph hKM').isHomBalanced_iff_exists_potential χ).mp hbal
    let lK : E((M'.restrictSubgraph hKM').graph) := ⟨l.1, hlK⟩
    have hl_eq : Set.inclusion hKM'.edgeSet_mono lK = l := Subtype.ext rfl
    have ht_coe : ((M'.restrictSubgraph hKM').orient.tail lK : α) = v₀ := by
      rw [M'.coe_restrictSubgraph_tail hKM' lK]
      rcases (M'.orient.isLink l).eq_and_eq_or_eq_and_eq hl with ⟨ht, _⟩ | ⟨ht, _⟩ <;> exact ht
    have hh_coe : ((M'.restrictSubgraph hKM').orient.head lK : α) = v₀ := by
      rw [M'.coe_restrictSubgraph_head hKM' lK]
      rcases (M'.orient.isLink l).eq_and_eq_or_eq_and_eq hl with ⟨_, hh⟩ | ⟨_, hh⟩ <;> exact hh
    have hsame : (M'.restrictSubgraph hKM').orient.tail lK =
        (M'.restrictSubgraph hKM').orient.head lK := Subtype.ext (ht_coe.trans hh_coe.symm)
    have h1 := hη lK
    rw [M'.restrictSubgraph_gain hKM' lK, hl_eq, hsame, mul_inv_cancel] at h1
    exact hχ h1
  have step_no_loop : ∀ {K : Graph α β} (hKM' : K ≤ M'.graph), E(K).Nonempty → v₀ ∈ V(K) →
      l.1 ∉ E(K) →
      V(K.deleteVerts {v₀}).ncard + 1 = V(K).ncard ∧
        E(K).ncard ≤ E(K.deleteVerts {v₀}).ncard + 1 ∧
        1 ≤ V(K.deleteVerts {v₀}).ncard ∧
        K.deleteVerts {v₀} ≤ (M'.deleteVertex v₀).graph := fun {K} hKM' hEK hv₀K hlK_not ↦ by
    have hinc_sub : K.incidenceSet v₀ ⊆ {e.1} := fun f hf ↦ by
      have hfM : f ∈ M'.graph.incidenceSet v₀ := incidenceSet_mono_le hKM' v₀ hf
      rw [hinc, mem_insert_iff] at hfM
      exact hfM.resolve_left fun hfl ↦ hlK_not (hfl ▸ K.incidenceSet_subset_edgeSet v₀ hf)
    have hKinc_le : K.incidenceCount v₀ ≤ 1 := by
      rw [Graph.incidenceCount_def]
      simpa using ncard_le_ncard hinc_sub (finite_singleton e.1)
    exact deleteVerts_subgraph_props hVfin hEfin hKM' hEK hv₀K hKinc_le fun f _ hfl ↦ by
      have hf_eq : f = e.1 := mem_singleton_iff.mp (hinc_sub hfl.inc_left)
      exact hv₁_ne (he.right_unique (hf_eq ▸ hfl.mono hKM')).symm
  refine isSplitTight_of_forall_nonempty_subgraph hVfin hEfin hcnt
    (fun K hKM' hEK ↦ ?_) (fun K hKM' hEK hbal ↦ ?_) (fun K hKM' hEK hbal ↦ ?_)
  · by_cases hv₀K : v₀ ∈ V(K)
    · by_cases hlK : l.1 ∈ E(K)
      · have hVK := Graph.ncard_vertexSet_deleteVerts_singleton hv₀K
          (hVfin.subset hKM'.vertexSet_mono)
        have hEK_cnt := K.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀
          (hEfin.subset hKM'.edgeSet_mono)
        have hK₀_le : K.deleteVerts {v₀} ≤ (M'.deleteVertex v₀).graph :=
          le_deleteVerts_singleton_of_notMem (Graph.deleteVerts_le.trans hKM') (by
            rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]; tauto)
        have hKinc_le : K.incidenceCount v₀ ≤ 2 := by
          rw [Graph.incidenceCount_def, ← hinc_cnt, Graph.incidenceCount_def]
          exact ncard_le_ncard (incidenceSet_mono_le hKM' v₀) (hinc ▸ toFinite _)
        by_cases hVK₀ : 1 ≤ V(K.deleteVerts {v₀}).ncard
        · have hsp₀ := (hM_del.1.isKLSparse.mono_le hK₀_le).ncard_edgeSet_add_le_of_one_le
            (by omega) hVK₀
          omega
        · have hVK₀_fin := (hVfin.subset hKM'.vertexSet_mono).subset
            (Graph.deleteVerts_le : K.deleteVerts {v₀} ≤ K).vertexSet_mono
          have hVK₀_eq : V(K.deleteVerts {v₀}) = ∅ :=
            (ncard_eq_zero hVK₀_fin).mp (by omega)
          have hEK₀_eq : E(K.deleteVerts {v₀}) = ∅ := eq_empty_of_forall_notMem fun f hf ↦ by
            obtain ⟨x, _, hxy⟩ := (K.deleteVerts {v₀}).exists_isLink_of_mem_edgeSet hf
            exact notMem_empty x (hVK₀_eq ▸ hxy.left_mem)
          have he_notK : e.1 ∉ K.incidenceSet v₀ := fun he_inc ↦ by
            have hlK_e : K.IsLink e.1 v₀ v₁.1 :=
              (hKM'.isLink_iff (K.incidenceSet_subset_edgeSet v₀ he_inc)).mpr he
            have hv₁_mem : v₁.1 ∈ V(K.deleteVerts {v₀}) := by
              rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
              exact ⟨hlK_e.right_mem, hv₁_ne.symm⟩
            exact notMem_empty v₁.1 (hVK₀_eq ▸ hv₁_mem)
          have hinc_sub : K.incidenceSet v₀ ⊆ {l.1} := fun f hf ↦ by
            have hfM := incidenceSet_mono_le hKM' v₀ hf
            rw [hinc, mem_insert_iff, mem_singleton_iff] at hfM
            exact mem_singleton_iff.mpr (hfM.resolve_right fun hfe ↦ he_notK (hfe ▸ hf))
          have hKinc1 : K.incidenceCount v₀ ≤ 1 := by
            rw [Graph.incidenceCount_def]
            simpa using ncard_le_ncard hinc_sub (finite_singleton l.1)
          have hEK₀0 : E(K.deleteVerts {v₀}).ncard = 0 := by rw [hEK₀_eq, ncard_empty]
          omega
      · obtain ⟨hVK, hEK_le, hVK₀_pos, hK₀_le⟩ := step_no_loop hKM' hEK hv₀K hlK
        have hsp₀ := (hM_del.1.isKLSparse.mono_le hK₀_le).ncard_edgeSet_add_le_of_one_le
          (by omega) hVK₀_pos
        omega
    · exact (hM_del.1.isKLSparse.mono_le (le_deleteVerts_singleton_of_notMem hKM' hv₀K))
        |>.ncard_edgeSet_add_le_of_nonempty hEK
  · by_cases hv₀K : v₀ ∈ V(K)
    · have hlK_not : l.1 ∉ E(K) := fun hlK ↦ not_homBal_of_loop hKM' hlK hbal
      obtain ⟨hVK, hEK_le, hVK₀_pos, hK₀_le⟩ := step_no_loop hKM' hEK hv₀K hlK_not
      have hbal₀ := isHomBalanced_deleteVertex_of_sub hKM' Graph.deleteVerts_le hK₀_le χ hbal
      have hsp₀ := (hM_del.2.1 hK₀_le hbal₀).ncard_edgeSet_add_le_of_one_le (by omega) hVK₀_pos
      omega
    · have hK_le : K ≤ (M'.deleteVertex v₀).graph := le_deleteVerts_singleton_of_notMem hKM' hv₀K
      have hbal₀ := isHomBalanced_deleteVertex_of_sub hKM' le_rfl hK_le χ hbal
      exact (hM_del.2.1 hK_le hbal₀).ncard_edgeSet_add_le_of_nonempty hEK
  · by_cases hv₀K : v₀ ∈ V(K)
    · by_cases hVK2 : V(K).ncard ≤ 2
      · exact ncard_edgeSet_add_three_le_of_isBalanced_of_le_two
          (hVfin.subset hKM'.vertexSet_mono) (hEfin.subset hKM'.edgeSet_mono) hbal hEK hVK2
      · have hlK_not : l.1 ∉ E(K) :=
          fun hlK ↦ not_homBal_of_loop hKM' hlK (hbal.isHomBalanced χ)
        obtain ⟨hVK, hEK_le, _, hK₀_le⟩ := step_no_loop hKM' hEK hv₀K hlK_not
        have hbal₀ := isBalanced_deleteVertex_of_sub hKM' Graph.deleteVerts_le hK₀_le hbal
        have hsp₀ := (hM_del.2.2 hK₀_le hbal₀).ncard_edgeSet_add_le_of_two_le
          (by omega) (by omega)
        omega
    · have hK_le : K ≤ (M'.deleteVertex v₀).graph := le_deleteVerts_singleton_of_notMem hKM' hv₀K
      have hbal₀ := isBalanced_deleteVertex_of_sub hKM' le_rfl hK_le hbal
      exact (hM_del.2.2 hK_le hbal₀).ncard_edgeSet_add_le_of_nonempty hEK

/-- Gained loop-$1$-extensions preserve `Graph.GainGraph.IsSplitTight`. -/
theorem IsGainedLoopOneExtWith.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    (hext : IsGainedLoopOneExtWith χ M M') : M'.IsSplitTight χ := by
  obtain ⟨v₀, hv₀⟩ := isGainedLoopOneExtWith_iff.mp hext
  exact hv₀.isSplitTight hM

/-- Gained $1$-extension at `v₀` preserves `Graph.GainGraph.IsSplitTight`. -/
theorem IsGainedOneExtAt.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} {v₀ : α} (hM : M.IsSplitTight χ)
    (hext : IsGainedOneExtAt M M' v₀) : M'.IsSplitTight χ := by
  rw [isGainedOneExtAt_iff] at hext
  obtain ⟨hv₀, hv₀M, e, e₁, e₂, e₃, v₃, h12, h23, h13, hdel, hinc, hl₁, hl₂, hl₃, hgain⟩ := hext
  have hv₁_ne : v₀ ≠ (M.orient.tail e).1 := fun h ↦ hv₀M (h ▸ (M.orient.tail e).2)
  have hv₂_ne : v₀ ≠ (M.orient.head e).1 := fun h ↦ hv₀M (h ▸ (M.orient.head e).2)
  have hv₃_ne : v₀ ≠ v₃.1 := fun h ↦ hv₀M (h ▸ v₃.2)
  have hno_loop : ∀ f ∈ E(M'.graph), ¬ M'.graph.IsLoopAt f v₀ := by
    intro f _ hfl
    have hmem : f ∈ M'.graph.incidenceSet v₀ := hfl.inc_left
    rw [hinc, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hv₁_ne (hl₁.right_unique hfl).symm
    · exact hv₂_ne (hl₂.right_unique hfl).symm
    · exact hv₃_ne (hl₃.right_unique hfl).symm
  have hVfinM := hM.1.isKLSparse.finite_vertexSet
  have hEfinM := hM.1.isKLSparse.finite_edgeSet
  have hGdel_eq : M'.graph.deleteVerts {v₀} = M.graph.deleteEdges {e.1} :=
    congrArg Graph.GainGraph.graph hdel
  have ⟨hVfin, hEfin⟩ := finite_of_deleteVerts
    (hGdel_eq ▸ hVfinM)
    (hGdel_eq ▸ hEfinM.subset Graph.deleteEdges_le.edgeSet_mono)
    (hinc ▸ toFinite _)
  have hinc_cnt : M'.graph.incidenceCount v₀ = 3 := by
    rw [Graph.incidenceCount_def, hinc,
      ncard_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr h12, Subtype.coe_ne_coe.mpr h13])
        (toFinite _),
      ncard_pair (Subtype.coe_ne_coe.mpr h23)]
  have hcnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard := by
    have hV_del := Graph.ncard_vertexSet_deleteVerts_singleton hv₀ hVfin
    have hE_del := M'.graph.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hEfin
    have hV_eq : V(M'.graph.deleteVerts {v₀}).ncard = V(M.graph).ncard := by
      rw [hGdel_eq]; rfl
    have hE_eq : E(M'.graph.deleteVerts {v₀}).ncard + 1 = E(M.graph).ncard := by
      rw [hGdel_eq, Graph.edgeSet_deleteEdges]
      exact ncard_sdiff_singleton_add_one e.2 hEfinM
    have := hM.1.ncard_edgeSet_add_eq
    omega
  have step_le2 : ∀ {K : Graph α β} (hKM' : K ≤ M'.graph), E(K).Nonempty → v₀ ∈ V(K) →
      K.incidenceCount v₀ ≤ 2 →
      V(K.deleteVerts {v₀}).ncard + 1 = V(K).ncard ∧
        E(K).ncard ≤ E(K.deleteVerts {v₀}).ncard + 2 ∧
        1 ≤ V(K.deleteVerts {v₀}).ncard ∧
        K.deleteVerts {v₀} ≤ M'.graph.deleteVerts {v₀} := fun {K} hKM' hEK hv₀K hinc2 ↦
    deleteVerts_subgraph_props hVfin hEfin hKM' hEK hv₀K hinc2
      fun f hf hfl ↦ hno_loop f (hKM'.edgeSet_mono hf) (hfl.mono hKM')
  refine isSplitTight_of_forall_nonempty_subgraph hVfin hEfin hcnt
    (fun K hKM' hEK ↦ ?_) (fun K hKM' hEK hbal ↦ ?_) (fun K hKM' hEK hbal ↦ ?_)
  · by_cases hv₀K : v₀ ∈ V(K)
    · have hKinc_le3 : K.incidenceCount v₀ ≤ 3 := by
        rw [Graph.incidenceCount_def, ← hinc_cnt, Graph.incidenceCount_def]
        exact ncard_le_ncard (incidenceSet_mono_le hKM' v₀) (hinc ▸ toFinite _)
      by_cases hinc2 : K.incidenceCount v₀ ≤ 2
      · obtain ⟨hVK, hEK_le, hVK₀_pos, hK₀_le⟩ := step_le2 hKM' hEK hv₀K hinc2
        have hK₀M : K.deleteVerts {v₀} ≤ M.graph :=
          (hGdel_eq ▸ hK₀_le).trans Graph.deleteEdges_le
        have hsp₀ := (hM.1.isKLSparse.mono_le hK₀M).ncard_edgeSet_add_le_of_one_le
          (by omega) hVK₀_pos
        omega
      · obtain ⟨K_M, hK_M, hEK_M, hVK_M, hEK_eq, _⟩ :=
          step_all3_of_oneExt hv₀M h12 h23 h13 hdel hinc hl₁ hl₂ hgain hVfin hEfin
            hKM' hv₀K (by omega) χ
        have hsp := (hM.1.isKLSparse.mono_le hK_M).ncard_edgeSet_add_le_of_nonempty hEK_M
        omega
    · have hK_del := le_deleteVerts_singleton_of_notMem hKM' hv₀K
      have hKM : K ≤ M.graph := (hGdel_eq ▸ hK_del).trans Graph.deleteEdges_le
      exact (hM.1.isKLSparse.mono_le hKM).ncard_edgeSet_add_le_of_nonempty hEK
  · by_cases hv₀K : v₀ ∈ V(K)
    · have hKinc_le3 : K.incidenceCount v₀ ≤ 3 := by
        rw [Graph.incidenceCount_def, ← hinc_cnt, Graph.incidenceCount_def]
        exact ncard_le_ncard (incidenceSet_mono_le hKM' v₀) (hinc ▸ toFinite _)
      by_cases hinc2 : K.incidenceCount v₀ ≤ 2
      · obtain ⟨hVK, hEK_le, hVK₀_pos, hK₀_le⟩ := step_le2 hKM' hEK hv₀K hinc2
        obtain ⟨hK₀M, hbal₀M⟩ :=
          old_homBal_of_deleteEdge_eq hdel χ hKM' Graph.deleteVerts_le hK₀_le hbal
        have hsp₀ := (hM.2.1 hK₀M hbal₀M).ncard_edgeSet_add_le_of_one_le (by omega) hVK₀_pos
        omega
      · obtain ⟨K_M, hK_M, hEK_M, hVK_M, hEK_eq, htrans⟩ :=
          step_all3_of_oneExt hv₀M h12 h23 h13 hdel hinc hl₁ hl₂ hgain hVfin hEfin
            hKM' hv₀K (by omega) χ
        have hsp := (hM.2.1 hK_M (htrans hbal)).ncard_edgeSet_add_le_of_nonempty hEK_M
        omega
    · have hK_del := le_deleteVerts_singleton_of_notMem hKM' hv₀K
      obtain ⟨hKM, hbalM⟩ := old_homBal_of_deleteEdge_eq hdel χ hKM' le_rfl hK_del hbal
      exact (hM.2.1 hKM hbalM).ncard_edgeSet_add_le_of_nonempty hEK
  · by_cases hv₀K : v₀ ∈ V(K)
    · by_cases hVK2 : V(K).ncard ≤ 2
      · exact ncard_edgeSet_add_three_le_of_isBalanced_of_le_two
          (hVfin.subset hKM'.vertexSet_mono) (hEfin.subset hKM'.edgeSet_mono) hbal hEK hVK2
      · have hKinc_le3 : K.incidenceCount v₀ ≤ 3 := by
          rw [Graph.incidenceCount_def, ← hinc_cnt, Graph.incidenceCount_def]
          exact ncard_le_ncard (incidenceSet_mono_le hKM' v₀) (hinc ▸ toFinite _)
        have hbal_id := (M'.restrictSubgraph hKM').isBalanced_iff_isHomBalanced_id.mp hbal
        by_cases hinc2 : K.incidenceCount v₀ ≤ 2
        · obtain ⟨hVK, hEK_le, _, hK₀_le⟩ := step_le2 hKM' hEK hv₀K hinc2
          obtain ⟨hK₀M, hbal₀_id⟩ :=
            old_homBal_of_deleteEdge_eq hdel (MonoidHom.id Γ) hKM' Graph.deleteVerts_le
              hK₀_le hbal_id
          have hbal₀M := (M.restrictSubgraph hK₀M).isBalanced_iff_isHomBalanced_id.mpr hbal₀_id
          have hsp₀ := (hM.2.2 hK₀M hbal₀M).ncard_edgeSet_add_le_of_two_le (by omega) (by omega)
          omega
        · obtain ⟨K_M, hK_M, hEK_M, hVK_M, hEK_eq, htrans⟩ :=
            step_all3_of_oneExt hv₀M h12 h23 h13 hdel hinc hl₁ hl₂ hgain hVfin hEfin
              hKM' hv₀K (by omega) (MonoidHom.id Γ)
          have hbal_KM :=
            (M.restrictSubgraph hK_M).isBalanced_iff_isHomBalanced_id.mpr (htrans hbal_id)
          have hsp := (hM.2.2 hK_M hbal_KM).ncard_edgeSet_add_le_of_nonempty hEK_M
          omega
    · have hK_del := le_deleteVerts_singleton_of_notMem hKM' hv₀K
      have hbal_id := (M'.restrictSubgraph hKM').isBalanced_iff_isHomBalanced_id.mp hbal
      obtain ⟨hKM, hbalM_id⟩ :=
        old_homBal_of_deleteEdge_eq hdel (MonoidHom.id Γ) hKM' le_rfl hK_del hbal_id
      have hbalM := (M.restrictSubgraph hKM).isBalanced_iff_isHomBalanced_id.mpr hbalM_id
      exact (hM.2.2 hKM hbalM).ncard_edgeSet_add_le_of_nonempty hEK

/-- Gained $1$-extensions preserve `Graph.GainGraph.IsSplitTight`. -/
theorem IsGainedOneExt.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ) (hext : IsGainedOneExt M M') :
    M'.IsSplitTight χ := by
  obtain ⟨v₀, hv₀⟩ := isGainedOneExt_iff.mp hext
  exact hv₀.isSplitTight hM

/-- One gained extension step (`0`-, `1`-, or `χ`-loop-`1`-extension) preserves `IsSplitTight`. -/
theorem IsGainedExtStep.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    (hstep : IsGainedExtStep χ M M') : M'.IsSplitTight χ := by
  rcases isGainedExtStep_iff.mp hstep with h0 | h1 | hl1
  · exact h0.isSplitTight hM
  · exact h1.isSplitTight hM
  · exact hl1.isSplitTight hM

/-- Every gain multigraph constructible from a `χ`-split-tight $K_1^1$ gain graph via gained
$0$-, $1$-, and `χ`-loop-$1$-extensions is `χ`-split-tight. -/
theorem IsConstructibleFromK11With.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (h : IsConstructibleFromK11With χ M) : M.IsSplitTight χ := by
  rw [isConstructibleFromK11With_def] at h
  obtain ⟨M₀, _, hM₀, hsteps⟩ := h
  induction hsteps with
  | refl => exact hM₀
  | tail _ hstep ih => exact hstep.isSplitTight ih

/-- Every `H`-gain multigraph (`H ≤ pmGroup`) constructible from an `H`-tight $K_1^1$ gain graph
via gained $0$-, $1$-, and loop-$1$-extensions is `H`-tight. -/
theorem IsConstructibleFromK11.isWallpaperTight {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) {M : Graph.GainGraph α β H} (h : IsConstructibleFromK11 hH M) :
    IsWallpaperTight H M := by
  rw [isWallpaperTight_iff_isSplitTight hH]
  exact ((isConstructibleFromK11_iff_with hH M).mp h).isSplitTight

end ExtensionSoundness

/-! ### Straightforward reductions: degree $2$, degree $3$ with a loop, and $1$ neighbour -/

section StraightforwardReductions

/-- A gained $0$-reduction at a vertex `v₀` preserves `Graph.GainGraph.IsSplitTight`. -/
theorem IsGainedZeroRedAt.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M_red : Graph.GainGraph α β Γ} {v₀ : α} (hM : M.IsSplitTight χ)
    (hred : IsGainedZeroRedAt M M_red v₀) : M_red.IsSplitTight χ := by
  rw [isGainedZeroRedAt_iff, isGainedZeroExtAt_iff] at hred
  obtain ⟨hv₀, hv₀_not, hdel, e₁, e₂, v₁, v₂, hne, hinc, hl₁, hl₂⟩ := hred
  have hv₁_ne : v₀ ≠ v₁.1 := fun h ↦ hv₀_not (h ▸ v₁.2)
  have hv₂_ne : v₀ ≠ v₂.1 := fun h ↦ hv₀_not (h ▸ v₂.2)
  have hVfin := hM.1.isKLSparse.finite_vertexSet
  have hEfin := hM.1.isKLSparse.finite_edgeSet
  have hV2 : 2 ≤ V(M.graph).ncard := by
    have hv₁M : v₁.1 ∈ V(M.graph) := hl₁.right_mem
    simpa [ncard_pair hv₁_ne] using ncard_le_ncard (pair_subset hv₀ hv₁M) hVfin
  have hloop : M.graph.loopSet v₀ = ∅ := eq_empty_of_forall_notMem fun f hf ↦ by
    have hfl : M.graph.IsLoopAt f v₀ := (M.graph.mem_loopSet v₀ f).mp hf
    have hmem : f ∈ M.graph.incidenceSet v₀ := hfl.inc_left
    rw [hinc, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hv₁_ne (hl₁.right_unique hfl).symm
    · exact hv₂_ne (hl₂.right_unique hfl).symm
  have hdeg := M.graph.degree_eq_incidenceCount_add_ncard_loopSet
    (hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀))
  rw [hloop, ncard_empty, add_zero, Graph.incidenceCount_def, hinc,
    ncard_pair (Subtype.coe_ne_coe.mpr hne)] at hdeg
  exact hdel ▸ (hM.isSplitTight_deleteVertex_of_degree_two hV2 hv₀ hdeg).2.2.2

/-- Every degree-$2$ vertex `v₀` of a `χ`-split-tight gain multigraph on at least $2$ vertices
admits a gained $0$-reduction preserving `IsSplitTight`. -/
theorem exists_isGainedZeroRedAt_of_degree_two {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ) (hV : 2 ≤ V(M.graph).ncard)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 2) :
    ∃ M_red : Graph.GainGraph α β Γ, IsGainedZeroRedAt M M_red v₀ ∧ M_red.IsSplitTight χ := by
  obtain ⟨hloop, hinc_cnt, _, hM_del⟩ :=
    hM.isSplitTight_deleteVertex_of_degree_two hV hv₀ hd
  rw [Graph.incidenceCount_def] at hinc_cnt
  obtain ⟨f₁, f₂, hf_ne, hinc⟩ := ncard_eq_two.mp hinc_cnt
  have hf₁M : f₁ ∈ E(M.graph) :=
    M.graph.incidenceSet_subset_edgeSet v₀ (hinc ▸ mem_insert f₁ _)
  have hf₂M : f₂ ∈ E(M.graph) :=
    M.graph.incidenceSet_subset_edgeSet v₀ (hinc ▸ mem_insert_of_mem _ (mem_singleton f₂))
  let e₁ : E(M.graph) := ⟨f₁, hf₁M⟩
  let e₂ : E(M.graph) := ⟨f₂, hf₂M⟩
  have hinc₁ : M.graph.Inc e₁.1 v₀ := (M.graph.mem_incidenceSet v₀ f₁).mp (hinc ▸ mem_insert f₁ _)
  have hinc₂ : M.graph.Inc e₂.1 v₀ :=
    (M.graph.mem_incidenceSet v₀ f₂).mp (hinc ▸ mem_insert_of_mem _ (mem_singleton f₂))
  have hnl₁ : ¬ M.graph.IsLoopAt e₁.1 v₀ := fun hl ↦
    notMem_empty e₁.1 (hloop ▸ (M.graph.mem_loopSet v₀ e₁.1).mpr hl)
  have hnl₂ : ¬ M.graph.IsLoopAt e₂.1 v₀ := fun hl ↦
    notMem_empty e₂.1 (hloop ▸ (M.graph.mem_loopSet v₀ e₂.1).mpr hl)
  have hv₁_del : (M.otherEnd v₀ e₁).1 ∈ V((M.deleteVertex v₀).graph) := by
    rw [Graph.GainGraph.deleteVertex_graph, Graph.vertexSet_deleteVerts, mem_sdiff,
      mem_singleton_iff]
    exact ⟨(M.otherEnd v₀ e₁).2, M.otherEnd_ne_of_not_isLoopAt hinc₁ hnl₁⟩
  have hv₂_del : (M.otherEnd v₀ e₂).1 ∈ V((M.deleteVertex v₀).graph) := by
    rw [Graph.GainGraph.deleteVertex_graph, Graph.vertexSet_deleteVerts, mem_sdiff,
      mem_singleton_iff]
    exact ⟨(M.otherEnd v₀ e₂).2, M.otherEnd_ne_of_not_isLoopAt hinc₂ hnl₂⟩
  refine ⟨M.deleteVertex v₀, ?_, hM_del⟩
  rw [isGainedZeroRedAt_iff, isGainedZeroExtAt_iff]
  refine ⟨hv₀, ?_, rfl, e₁, e₂, ⟨(M.otherEnd v₀ e₁).1, hv₁_del⟩,
    ⟨(M.otherEnd v₀ e₂).1, hv₂_del⟩, fun hEq ↦ hf_ne (congrArg Subtype.val hEq), hinc,
    M.isLink_otherEnd_of_inc hinc₁, M.isLink_otherEnd_of_inc hinc₂⟩
  rw [Graph.GainGraph.deleteVertex_graph, Graph.vertexSet_deleteVerts, mem_sdiff,
    mem_singleton_iff]
  tauto

/-- A gained $0$-reduction on a `pm`-tight gain multigraph preserves `IsPmTight`. -/
theorem IsGainedZeroRedAt.isPmTight {α β : Type*}
    {M M_red : Graph.GainGraph α β pmGroup} {v₀ : α} (hM : IsPmTight M)
    (hred : IsGainedZeroRedAt M M_red v₀) : IsPmTight M_red := by
  rw [isPmTight_iff_isSplitTight] at hM ⊢
  exact hred.isSplitTight hM

/-- Every degree-$2$ vertex of a `pm`-tight gain multigraph on at least $2$ vertices admits a
gained $0$-reduction preserving `IsPmTight`. -/
theorem exists_isGainedZeroRedAt_isPmTight_of_degree_two {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hM : IsPmTight M) (hV : 2 ≤ V(M.graph).ncard)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 2) :
    ∃ M_red : Graph.GainGraph α β pmGroup, IsGainedZeroRedAt M M_red v₀ ∧ IsPmTight M_red := by
  obtain ⟨M_red, hred, htight⟩ :=
    exists_isGainedZeroRedAt_of_degree_two ((isPmTight_iff_isSplitTight M).mp hM) hV hv₀ hd
  exact ⟨M_red, hred, (isPmTight_iff_isSplitTight M_red).mpr htight⟩

/-- A gained loop-$1$-reduction at `v₀` preserves `Graph.GainGraph.IsSplitTight`. -/
theorem IsGainedLoopOneRedAtWith.isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M_red : Graph.GainGraph α β Γ} {v₀ : α} (hM : M.IsSplitTight χ)
    (hred : IsGainedLoopOneRedAtWith χ M M_red v₀) : M_red.IsSplitTight χ := by
  rw [isGainedLoopOneRedAtWith_iff, isGainedLoopOneExtAtWith_iff] at hred
  obtain ⟨hv₀, hv₀_not, hdel, l, e, v₁, hinc, hl, he, _⟩ := hred
  have hv₁_ne : v₀ ≠ v₁.1 := fun h ↦ hv₀_not (h ▸ v₁.2)
  have hle_ne : l ≠ e := fun hEq ↦ hv₁_ne (hl.right_unique (hEq ▸ he))
  have hEfin := hM.1.isKLSparse.finite_edgeSet
  have hloop_eq : M.graph.loopSet v₀ = {l.1} := by
    refine Subset.antisymm (fun f hf ↦ ?_)
      (singleton_subset_iff.mpr ((M.graph.mem_loopSet v₀ l.1).mpr hl))
    have hfl : M.graph.IsLoopAt f v₀ := (M.graph.mem_loopSet v₀ f).mp hf
    have hmem : f ∈ M.graph.incidenceSet v₀ := hfl.inc_left
    rw [hinc, mem_insert_iff, mem_singleton_iff] at hmem
    exact mem_singleton_iff.mpr (hmem.resolve_right fun hfe ↦
      hv₁_ne (he.right_unique (hfe ▸ hfl)).symm)
  have hdeg := M.graph.degree_eq_incidenceCount_add_ncard_loopSet
    (hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀))
  rw [hloop_eq, ncard_singleton, Graph.incidenceCount_def, hinc,
    ncard_pair (Subtype.coe_ne_coe.mpr hle_ne)] at hdeg
  exact hdel ▸ (hM.isSplitTight_deleteVertex_of_degree_three_loop hv₀ hdeg hl).2.2.2.2

/-- Every degree-$3$ vertex `v₀` incident to a loop in a `χ`-split-tight gain multigraph admits
a gained loop-$1$-reduction preserving `IsSplitTight`. -/
theorem exists_isGainedLoopOneRedAtWith_of_degree_three_loop {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : (M.graph.loopSet v₀).Nonempty) :
    ∃ M_red : Graph.GainGraph α β Γ,
      IsGainedLoopOneRedAtWith χ M M_red v₀ ∧ M_red.IsSplitTight χ := by
  obtain ⟨l₀, hl₀⟩ := hloop
  have hl_loop : M.graph.IsLoopAt l₀ v₀ := (M.graph.mem_loopSet v₀ l₀).mp hl₀
  let l : E(M.graph) := ⟨l₀, hl_loop.edge_mem⟩
  obtain ⟨hloop_set, hinc_cnt, hχ, _, hM_del⟩ :=
    hM.isSplitTight_deleteVertex_of_degree_three_loop hv₀ hd (l := l) hl_loop
  rw [Graph.incidenceCount_def] at hinc_cnt
  obtain ⟨a, b, hab, hinc⟩ := ncard_eq_two.mp hinc_cnt
  have hl_ab : l.1 ∈ ({a, b} : Set β) := hinc ▸ hl_loop.inc_left
  obtain ⟨e₀, he₀_ne, hinc_pair⟩ : ∃ e₀ : β, e₀ ≠ l.1 ∧ M.graph.incidenceSet v₀ = {l.1, e₀} := by
    rcases mem_insert_iff.mp hl_ab with rfl | hlb
    · exact ⟨b, hab.symm, hinc⟩
    · rw [mem_singleton_iff] at hlb
      subst hlb
      exact ⟨a, hab, hinc.trans (pair_comm a l.1)⟩
  have he₀M : e₀ ∈ E(M.graph) :=
    M.graph.incidenceSet_subset_edgeSet v₀ (hinc_pair ▸ mem_insert_of_mem _ (mem_singleton e₀))
  let e : E(M.graph) := ⟨e₀, he₀M⟩
  have hinc_e : M.graph.Inc e.1 v₀ :=
    (M.graph.mem_incidenceSet v₀ e₀).mp (hinc_pair ▸ mem_insert_of_mem _ (mem_singleton e₀))
  have hnl_e : ¬ M.graph.IsLoopAt e.1 v₀ := fun hfl ↦
    he₀_ne (mem_singleton_iff.mp (hloop_set ▸ (M.graph.mem_loopSet v₀ e.1).mpr hfl))
  have hv₁_del : (M.otherEnd v₀ e).1 ∈ V((M.deleteVertex v₀).graph) := by
    rw [Graph.GainGraph.deleteVertex_graph, Graph.vertexSet_deleteVerts, mem_sdiff,
      mem_singleton_iff]
    exact ⟨(M.otherEnd v₀ e).2, M.otherEnd_ne_of_not_isLoopAt hinc_e hnl_e⟩
  refine ⟨M.deleteVertex v₀, ?_, hM_del⟩
  rw [isGainedLoopOneRedAtWith_iff, isGainedLoopOneExtAtWith_iff]
  refine ⟨hv₀, ?_, rfl, l, e, ⟨(M.otherEnd v₀ e).1, hv₁_del⟩, hinc_pair, hl_loop,
    M.isLink_otherEnd_of_inc hinc_e, hχ⟩
  rw [Graph.GainGraph.deleteVertex_graph, Graph.vertexSet_deleteVerts, mem_sdiff,
    mem_singleton_iff]
  tauto

/-- A gained loop-$1$-reduction on a `pm`-tight gain multigraph preserves `IsPmTight`. -/
theorem IsGainedLoopOneRedAtWith.isPmTight {α β : Type*}
    {M M_red : Graph.GainGraph α β pmGroup} {v₀ : α} (hM : IsPmTight M)
    (hred : IsGainedLoopOneRedAtWith (subgroupReflectionSignHom le_rfl) M M_red v₀) :
    IsPmTight M_red := by
  rw [isPmTight_iff_isSplitTight] at hM ⊢
  exact hred.isSplitTight hM

/-- Every degree-$3$ vertex incident to a loop in a `pm`-tight gain multigraph admits a gained
loop-$1$-reduction preserving `IsPmTight`. -/
theorem exists_isGainedLoopOneRedAtWith_isPmTight_of_degree_three_loop {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hM : IsPmTight M)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : (M.graph.loopSet v₀).Nonempty) :
    ∃ M_red : Graph.GainGraph α β pmGroup,
      IsGainedLoopOneRedAtWith (subgroupReflectionSignHom le_rfl) M M_red v₀ ∧
        IsPmTight M_red := by
  obtain ⟨M_red, hred, htight⟩ := exists_isGainedLoopOneRedAtWith_of_degree_three_loop
    ((isPmTight_iff_isSplitTight M).mp hM) hv₀ hd hloop
  exact ⟨M_red, hred, (isPmTight_iff_isSplitTight M_red).mpr htight⟩

private lemma restrictSubgraph_labelled_of_eq {α β Γ : Type*}
    {L₁ L₂ : Graph.LabelledGraph α β Γ} (hEq : L₁ = L₂) {H : Graph α β}
    (h₁ : H ≤ L₁.graph) (h₂ : H ≤ L₂.graph) :
    L₁.restrictSubgraph h₁ = L₂.restrictSubgraph h₂ := by
  subst hEq; rfl

private lemma exists_one_neighbour_reduction_of_chi_ne {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅) (hv₁_del : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    {e_i e_j e_k : E(M.graph)} (hij : e_i ≠ e_j) (hjk : e_j ≠ e_k) (hik : e_i ≠ e_k)
    (hinc : M.graph.incidenceSet v₀ = {e_i.1, e_j.1, e_k.1})
    (hl_i : M.graph.IsLink e_i.1 v₀ v₁) (hl_j : M.graph.IsLink e_j.1 v₀ v₁)
    (hl_k : M.graph.IsLink e_k.1 v₀ v₁)
    (hχ_ne : χ (M.outwardGain v₀ e_i) ≠ χ (M.outwardGain v₀ e_j)) :
    ∃ M_red : Graph.GainGraph α β Γ, IsGainedOneRedAt M M_red v₀ ∧ M_red.IsSplitTight χ := by
  let he_not := notMem_edgeSet_deleteVerts_of_inc hl_i.inc_left
  let L := candidateOneRedLabelled M v₀ e_i e_j hl_i.inc_left hv₁_del hv₁_del
  have h21 : L.graph.IsKLTight 2 1 := by
    by_contra hnot
    obtain ⟨G₀, hG₀⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop
      e_i e_j hl_i.inc_left hv₁_del hv₁_del).mp hnot
    rw [isTight21Blocker_iff] at hG₀
    obtain ⟨hG₀M, ht₀, hv₁₀, _, hv₀₀⟩ := hG₀
    have hKM : attachStar3 M.graph v₀ e_i.1 e_j.1 e_k.1 G₀ ≤ M.graph := attachStar3_le hv₀ hG₀M
    obtain ⟨hVK, hEK⟩ := ncard_attachStar3 hG₀M ht₀.isKLSparse.finite_vertexSet
      ht₀.isKLSparse.finite_edgeSet hv₀₀ (Subtype.coe_ne_coe.mpr hij)
      (Subtype.coe_ne_coe.mpr hjk) (Subtype.coe_ne_coe.mpr hik) hv₁₀ hv₁₀ hv₁₀ hl_i hl_j hl_k
    have hEK_ne : E(attachStar3 M.graph v₀ e_i.1 e_j.1 e_k.1 G₀).Nonempty :=
      ⟨e_i.1, (edgeSet_attachStar3 hG₀M hv₁₀ hv₁₀ hv₁₀ hl_i hl_j hl_k) ▸
        Or.inr (mem_insert _ _)⟩
    have hle := (hM.1.isKLSparse.mono_le hKM).ncard_edgeSet_add_le_of_nonempty hEK_ne
    have := ht₀.ncard_edgeSet_add_eq
    omega
  have hnot_homBal : ∀ {H : Graph α β} (hHL : H ≤ L.graph), e_i.1 ∈ E(H) →
      ¬ (L.restrictSubgraph hHL).IsHomBalanced χ := by
    intro H hHL heH hbal
    obtain ⟨η, hη⟩ := ((L.restrictSubgraph hHL).isHomBalanced_iff_exists_potential χ).mp hbal
    let eH : E((L.restrictSubgraph hHL).graph) := ⟨e_i.1, heH⟩
    have hg := hη eH
    rw [L.restrictSubgraph_gain hHL eH,
      candidateOneRedLabelled_gain_new M v₀ e_i e_j hl_i.inc_left hv₁_del hv₁_del
        (hHL.edgeSet_mono heH)] at hg
    have ht_coe : ((L.restrictSubgraph hHL).orient.tail eH : α) = v₁ :=
      (L.coe_restrictSubgraph_tail hHL eH).trans
        (Graph.Orientation.coe_deleteVertexAddEdge_tail_new _ he_not hv₁_del hv₁_del _)
    have hh_coe : ((L.restrictSubgraph hHL).orient.head eH : α) = v₁ :=
      (L.coe_restrictSubgraph_head hHL eH).trans
        (Graph.Orientation.coe_deleteVertexAddEdge_head_new _ he_not hv₁_del hv₁_del _)
    have hsame : (L.restrictSubgraph hHL).orient.tail eH =
        (L.restrictSubgraph hHL).orient.head eH := Subtype.ext (ht_coe.trans hh_coe.symm)
    rw [hsame, mul_inv_cancel, map_mul, map_inv] at hg
    exact hχ_ne (inv_mul_eq_one.mp hg)
  have hdel_le : M.graph.deleteVerts {v₀} ≤ L.graph :=
    Graph.deleteVerts_le_deleteVertexAddEdge he_not hv₁_del hv₁_del
  have hrestrict_eq : ∀ {H : Graph α β} (hHL : H ≤ L.graph)
      (hHdel : H ≤ M.graph.deleteVerts {v₀}),
      L.restrictSubgraph hHL =
        (M.restrictSubgraph (hHdel.trans Graph.deleteVerts_le)).toLabelledGraph := by
    intro H hHL hHdel
    have hH_dv : H ≤ (M.deleteVertex v₀).graph := hHdel
    have h1 : L.restrictSubgraph hHL = (L.restrictSubgraph hdel_le).restrictSubgraph hHdel :=
      (L.restrictSubgraph_restrictSubgraph hdel_le hHdel).symm
    have h2 : (L.restrictSubgraph hdel_le).restrictSubgraph hHdel =
        (M.deleteVertex v₀).toLabelledGraph.restrictSubgraph hH_dv :=
      restrictSubgraph_labelled_of_eq
        (restrictSubgraph_candidateOneRedLabelled_deleteVerts M v₀ e_i e_j hl_i.inc_left
          hv₁_del hv₁_del) hHdel hH_dv
    rw [h1, h2, (M.deleteVertex v₀).toLabelledGraph_restrictSubgraph hH_dv,
      restrictSubgraph_deleteVertex M v₀ hH_dv]
  have hL : L.IsSplitTight χ := by
    rw [Graph.LabelledGraph.isSplitTight_iff]
    refine ⟨h21, fun H hHL hbal ↦ ?_, fun H hHL hbal ↦ ?_⟩
    · rcases Graph.deleteVertexAddEdge_subgraph_dichotomy he_not hv₁_del hv₁_del hHL with
        ⟨_, hHdel⟩ | ⟨heH, _, _⟩
      · rw [hrestrict_eq hHL hHdel, Graph.GainGraph.isHomBalanced_toLabelledGraph_iff] at hbal
        exact hM.2.1 (hHdel.trans Graph.deleteVerts_le) hbal
      · exact (hnot_homBal hHL heH hbal).elim
    · rcases Graph.deleteVertexAddEdge_subgraph_dichotomy he_not hv₁_del hv₁_del hHL with
        ⟨_, hHdel⟩ | ⟨heH, _, _⟩
      · rw [hrestrict_eq hHL hHdel, Graph.GainGraph.isBalanced_toLabelledGraph_iff] at hbal
        exact hM.2.2 (hHdel.trans Graph.deleteVerts_le) hbal
      · obtain ⟨η, hη⟩ := (L.restrictSubgraph hHL).isBalanced_iff_exists_potential.mp hbal
        have hbalχ : (L.restrictSubgraph hHL).IsHomBalanced χ :=
          ((L.restrictSubgraph hHL).isHomBalanced_iff_exists_potential χ).mpr
            ⟨fun x ↦ χ (η x), fun d ↦ by rw [hη d, map_mul, map_inv]⟩
        exact (hnot_homBal hHL heH hbalχ).elim
  exact ⟨candidateOneRed M v₀ e_i e_j hl_i.inc_left hv₁_del hv₁_del hL,
    isGainedOneRedAt_candidateOneRed hv₀ hij hjk hik hinc hv₁_del hv₁_del hv₁_del
      hl_i hl_j hl_k hL,
    isSplitTight_candidateOneRed M v₀ e_i e_j hl_i.inc_left hv₁_del hv₁_del hL⟩

/-- Every loopless degree-$3$ vertex `v₀` with $1$ distinct neighbour (a triple of parallel
incident edges) in a `χ`-split-tight gain multigraph admits a gained $1$-reduction preserving
`IsSplitTight`. -/
theorem exists_isGainedOneRedAt_of_degree_three_one_neighbour {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hnbr : {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}.ncard = 1) :
    ∃ M_red : Graph.GainGraph α β Γ, IsGainedOneRedAt M M_red v₀ ∧ M_red.IsSplitTight χ := by
  obtain ⟨v₁, hv₁_set⟩ := ncard_eq_one.mp hnbr
  have hv₁_mem : v₁ ∈ {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w} := hv₁_set ▸ mem_singleton v₁
  obtain ⟨hv₁_ne, hadj₁⟩ := hv₁_mem
  have hv₁M : v₁ ∈ V(M.graph) := hadj₁.right_mem
  have hv₁_del : v₁ ∈ V(M.graph.deleteVerts {v₀}) := by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    exact ⟨hv₁M, hv₁_ne⟩
  have hEfin := hM.1.isKLSparse.finite_edgeSet
  have hdeg := M.graph.degree_eq_incidenceCount_add_ncard_loopSet
    (hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀))
  rw [hloop, ncard_empty, add_zero, Graph.incidenceCount_def] at hdeg
  obtain ⟨f₁, f₂, f₃, h12, h13, h23, hinc⟩ := ncard_eq_three.mp (hdeg.symm.trans hd)
  let e₁ : E(M.graph) :=
    ⟨f₁, M.graph.incidenceSet_subset_edgeSet v₀ (hinc ▸ mem_insert f₁ _)⟩
  let e₂ : E(M.graph) :=
    ⟨f₂, M.graph.incidenceSet_subset_edgeSet v₀
      (hinc ▸ mem_insert_of_mem _ (mem_insert f₂ _))⟩
  let e₃ : E(M.graph) :=
    ⟨f₃, M.graph.incidenceSet_subset_edgeSet v₀
      (hinc ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton f₃)))⟩
  have link_v₁ : ∀ e : E(M.graph), e.1 ∈ M.graph.incidenceSet v₀ → M.graph.IsLink e.1 v₀ v₁ := by
    intro e he_inc
    have hnl : ¬ M.graph.IsLoopAt e.1 v₀ := fun hl ↦
      notMem_empty e.1 (hloop ▸ (M.graph.mem_loopSet v₀ e.1).mpr hl)
    have hl_other := M.isLink_otherEnd_of_inc he_inc
    have hne_other := M.otherEnd_ne_of_not_isLoopAt he_inc hnl
    have hw_mem : (M.otherEnd v₀ e).1 ∈ ({v₁} : Set α) :=
      hv₁_set ▸ ⟨hne_other, ⟨e.1, hl_other⟩⟩
    rwa [mem_singleton_iff.mp hw_mem] at hl_other
  have hl₁ := link_v₁ e₁ (hinc ▸ mem_insert f₁ _)
  have hl₂ := link_v₁ e₂ (hinc ▸ mem_insert_of_mem _ (mem_insert f₂ _))
  have hl₃ := link_v₁ e₃ (hinc ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton f₃)))
  have he12 : e₁ ≠ e₂ := fun h ↦ h12 (congrArg Subtype.val h)
  have he23 : e₂ ≠ e₃ := fun h ↦ h23 (congrArg Subtype.val h)
  have he13 : e₁ ≠ e₃ := fun h ↦ h13 (congrArg Subtype.val h)
  by_cases hχ12 : χ (M.outwardGain v₀ e₁) = χ (M.outwardGain v₀ e₂)
  · by_cases hχ23 : χ (M.outwardGain v₀ e₂) = χ (M.outwardGain v₀ e₃)
    · exfalso
      let H₁ : Graph α β := Graph.noEdge {v₁} β
      have hH₁M : H₁ ≤ M.graph :=
        { vertexSet_mono := singleton_subset_iff.mpr hv₁M
          isLink_mono := fun _ _ _ hf ↦ by simp [H₁] at hf }
      have hv₀H₁ : v₀ ∉ V(H₁) := by simp [H₁, hv₁_ne.symm]
      have hv₁H₁ : v₁ ∈ V(H₁) := by simp [H₁]
      have hKM : attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 H₁ ≤ M.graph := attachStar3_le hv₀ hH₁M
      have hbalK : (M.restrictSubgraph hKM).IsHomBalanced χ :=
        isHomBalanced_attachStar3 M χ hH₁M hv₀ hv₀H₁ hv₁H₁ hv₁H₁ hv₁H₁ hl₁ hl₂ hl₃
          (fun _ ↦ (χ (M.outwardGain v₀ e₁))⁻¹)
          (fun d ↦ by exfalso; simpa [H₁] using d.2)
          rfl (by rw [hχ12]) (by rw [hχ12, hχ23])
      obtain ⟨hVK, hEK⟩ := ncard_attachStar3 hH₁M (by simp [H₁]) (by simp [H₁]) hv₀H₁
        (Subtype.coe_ne_coe.mpr he12) (Subtype.coe_ne_coe.mpr he23) (Subtype.coe_ne_coe.mpr he13)
        hv₁H₁ hv₁H₁ hv₁H₁ hl₁ hl₂ hl₃
      have hVH₁ : V(H₁).ncard = 1 := by simp [H₁]
      have hEH₁ : E(H₁).ncard = 0 := by simp [H₁]
      exact hM.not_isHomBalanced_of_ncard_eq hKM (by omega) hbalK
    · have hinc' : M.graph.incidenceSet v₀ = {e₂.1, e₃.1, e₁.1} := by
        dsimp only [e₁, e₂, e₃]
        ext x; rw [hinc]; simp [or_left_comm, or_comm]
      exact exists_one_neighbour_reduction_of_chi_ne hM hv₀ hd hloop hv₁_del
        he23 he13.symm he12.symm hinc' hl₂ hl₃ hl₁ hχ23
  · exact exists_one_neighbour_reduction_of_chi_ne hM hv₀ hd hloop hv₁_del
      he12 he23 he13 hinc hl₁ hl₂ hl₃ hχ12

/-- Every loopless degree-$3$ vertex with $1$ distinct neighbour in a `pm`-tight gain multigraph
admits a gained $1$-reduction preserving `IsPmTight`. -/
theorem exists_isGainedOneRedAt_isPmTight_of_degree_three_one_neighbour {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hM : IsPmTight M)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hnbr : {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}.ncard = 1) :
    ∃ M_red : Graph.GainGraph α β pmGroup, IsGainedOneRedAt M M_red v₀ ∧ IsPmTight M_red := by
  obtain ⟨M_red, hred, htight⟩ := exists_isGainedOneRedAt_of_degree_three_one_neighbour
    ((isPmTight_iff_isSplitTight M).mp hM) hv₀ hd hloop hnbr
  exact ⟨M_red, hred, (isPmTight_iff_isSplitTight M_red).mpr htight⟩

end StraightforwardReductions

end Papers.arxiv_2502_14392
