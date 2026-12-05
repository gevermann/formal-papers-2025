module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.BrokenCircuit
public import Papers.arxiv_2505_04366.RootedForest

/-!
# Broken-Circuit-Free Rooted Trees and the Contraction Recurrence

Formalization of BCF rooted trees $\mathcal{F}_{G, v}$, the unconditional vertex-component expansion
of `SimpleGraph.forestPolynomial`, and the contraction and deletion--contraction difference
recurrences in Section 4 of Ferenc Bencs and
Guus Regts, *Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free
graphs* (`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

## Main declarations

- **BCF rooted trees & vertex-component expansion**: `IsBCFRootedTreeAt`, `isBCFRootedTreeAt_iff`,
  `forestPolynomial_eq_finsum_bcfRootedTree`, `aeval_forestPolynomial_eq_finsum_bcfRootedTree`.
- **Contraction & difference recurrences**:
  `induce_deleteEdges_singleton_compl_of_mem`,
  `forestPolynomial_contractEdge_eq_finsum_bcfRootedTree`,
  `aeval_forestPolynomial_contractEdge_eq_finsum_bcfRootedTree`,
  `forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree`,
  `aeval_forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree`,
  `exists_linearOrder_min_max_incident`.

## Source correspondence

- `\label{sec:general}` ($\mathcal{F}_{G, v}$): `IsBCFRootedTreeAt`,
  `forestPolynomial_eq_finsum_bcfRootedTree`.
- `\label{lem:expand G/e}`: `forestPolynomial_contractEdge_eq_finsum_bcfRootedTree`,
  `forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

/-! ### 1. BCF Rooted Trees and Unconditional Vertex-Component Expansion -/

section BCFRootedTrees

variable {V : Type*}

/-- An edge set `T` is a **broken-circuit-free (BCF) rooted tree at `v`** in `(G, ord)`
($T \in \mathcal{F}_{G, v}$). -/
def IsBCFRootedTreeAt (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) (v : V)
    (T : Set (Sym2 V)) : Prop :=
  G.IsBrokenCircuitFree ord T ∧ IsRootedTreeAt G v T

theorem isBCFRootedTreeAt_def (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) (v : V)
    (T : Set (Sym2 V)) :
    IsBCFRootedTreeAt G ord v T = (G.IsBrokenCircuitFree ord T ∧ IsRootedTreeAt G v T) := by rfl

@[grind =]
theorem isBCFRootedTreeAt_iff {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)} {v : V}
    {T : Set (Sym2 V)} :
    IsBCFRootedTreeAt G ord v T ↔ G.IsBrokenCircuitFree ord T ∧ IsRootedTreeAt G v T := by rfl

/-- Every BCF rooted tree at `v` is broken-circuit-free in `(G, ord)`. -/
theorem IsBCFRootedTreeAt.isBrokenCircuitFree {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {v : V} {T : Set (Sym2 V)} (h : IsBCFRootedTreeAt G ord v T) :
    G.IsBrokenCircuitFree ord T := h.1

/-- Every BCF rooted tree at `v` is a rooted tree at `v` in `G`. -/
theorem IsBCFRootedTreeAt.isRootedTreeAt {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {v : V} {T : Set (Sym2 V)} (h : IsBCFRootedTreeAt G ord v T) : IsRootedTreeAt G v T := h.2

/-- Every BCF rooted tree at `v` is a subset of `G.edgeSet`. -/
theorem IsBCFRootedTreeAt.subset_edgeSet {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {v : V} {T : Set (Sym2 V)} (h : IsBCFRootedTreeAt G ord v T) : T ⊆ G.edgeSet :=
  h.1.subset_edgeSet

@[simp]
theorem isBCFRootedTreeAt_empty (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) (v : V) :
    IsBCFRootedTreeAt G ord v ∅ :=
  ⟨G.isBrokenCircuitFree_empty ord, isRootedTreeAt_empty G v⟩

private def compEdgesAt (u : V) (F : Set (Sym2 V)) : Set (Sym2 V) :=
  {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w}

private lemma compEdgesAt_subset (u : V) (F : Set (Sym2 V)) : compEdgesAt u F ⊆ F :=
  fun _ he ↦ he.1

private lemma walk_reachable_mem_support {H : SimpleGraph V} {a b z : V} (p : H.Walk a b)
    (hz : z ∈ p.support) : H.Reachable a z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; rfl
  | cons hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ Reachable.refl _) fun h ↦ hadj.reachable.trans (ih h)

private lemma reachable_compEdgesAt_iff {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : F ⊆ G.edgeSet) (u x : V) :
    (SimpleGraph.fromEdgeSet (compEdgesAt u F)).Reachable u x ↔
      (SimpleGraph.fromEdgeSet F).Reachable u x := by
  refine ⟨fun hr ↦ hr.mono (fromEdgeSet_mono (compEdgesAt_subset u F)), fun ⟨p⟩ ↦ ⟨p.transfer _ ?_⟩⟩
  intro e he
  have hed := p.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_fromEdgeSet] at hed ⊢
  refine ⟨⟨hed.1, ?_⟩, G.not_isDiag_of_mem_edgeSet (hF hed.1)⟩
  induction e using Sym2.ind with | _ a b =>
  exact ⟨a, Sym2.mem_mk_left a b,
    walk_reachable_mem_support p (p.fst_mem_support_of_mem_edges he)⟩

private lemma rootedTreeVerts_compEdgesAt {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : F ⊆ G.edgeSet) (u : V) :
    rootedTreeVerts u (compEdgesAt u F) = {x : V | (SimpleGraph.fromEdgeSet F).Reachable u x} := by
  ext x; rw [mem_rootedTreeVerts_iff]; exact reachable_compEdgesAt_iff hF u x

private lemma isBCFRootedTreeAt_compEdgesAt {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {F : Set (Sym2 V)} (hF : G.IsBrokenCircuitFree ord F) (u : V) :
    IsBCFRootedTreeAt G ord u (compEdgesAt u F) := by
  refine ⟨hF.mono_subset (compEdgesAt_subset u F), ?_⟩
  rw [isRootedTreeAt_iff]
  refine ⟨(compEdgesAt_subset u F).trans hF.subset_edgeSet,
    hF.isAcyclic.anti (fromEdgeSet_mono (compEdgesAt_subset u F)), fun e he ↦ ?_⟩
  obtain ⟨w, hw, hr⟩ := he.2
  exact ⟨w, hw, (reachable_compEdgesAt_iff hF.subset_edgeSet u w).mpr hr⟩

private lemma bcf_union_compl_image {H : SimpleGraph V} {ord : LinearOrder (Sym2 V)} {u : V}
    {T : Set (Sym2 V)} (hT : IsBCFRootedTreeAt H ord u T)
    {F' : Set (Sym2 ((rootedTreeVerts u T)ᶜ : Set V))}
    (hF' : (H.induce (rootedTreeVerts u T)ᶜ).IsBrokenCircuitFree
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T)ᶜ))) F') :
    let embSc := Function.Embedding.subtype (· ∈ (rootedTreeVerts u T)ᶜ)
    H.IsBrokenCircuitFree ord (T ∪ Sym2.map embSc '' F') ∧
      Disjoint T (Sym2.map embSc '' F') ∧
      compEdgesAt u (T ∪ Sym2.map embSc '' F') = T ∧
      Sym2.map embSc ⁻¹' (T ∪ Sym2.map embSc '' F') = F' := by
  intro embSc
  let S := rootedTreeVerts u T
  let embS := Function.Embedding.subtype (· ∈ S)
  have hT_mem : ∀ e ∈ T, ∀ x ∈ e, x ∈ S := fun e he x hx ↦
    mem_rootedTreeVerts_iff.mpr (hT.isRootedTreeAt.reachable_of_mem_edge he hx)
  have hF'_mem : ∀ e ∈ Sym2.map embSc '' F', ∀ x ∈ e, x ∉ S := by
    rintro _ ⟨e₀, _, rfl⟩ x hx
    induction e₀ using Sym2.ind with | _ a b =>
    exact (Sym2.mem_iff.mp hx).elim (· ▸ a.2) (· ▸ b.2)
  have hdisj : Disjoint T (Sym2.map embSc '' F') := Set.disjoint_left.mpr fun e heT heF' ↦ by
    induction e using Sym2.ind with | _ a b =>
    exact hF'_mem s(a, b) heF' a (Sym2.mem_mk_left a b)
      (hT_mem s(a, b) heT a (Sym2.mem_mk_left a b))
  have hsplit : ∀ e ∈ T ∪ Sym2.map embSc '' F', (∀ x ∈ e, x ∈ S) ∨ (∀ x ∈ e, x ∉ S) :=
    fun e he ↦ he.elim (fun h ↦ Or.inl (hT_mem e h)) (fun h ↦ Or.inr (hF'_mem e h))
  have hpreS : Sym2.map embS ⁻¹' (T ∪ Sym2.map embSc '' F') = Sym2.map embS ⁻¹' T := by
    ext e; induction e using Sym2.ind with | _ a b =>
    refine ⟨fun h ↦ h.resolve_right fun h' ↦ hF'_mem _ h' a.1 (Sym2.mem_mk_left a.1 b.1) a.2,
      Or.inl⟩
  have hpreSc : Sym2.map embSc ⁻¹' (T ∪ Sym2.map embSc '' F') = F' := by
    have hT0 : Sym2.map embSc ⁻¹' T = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b =>
      exact ⟨fun h ↦ (a.2 (hT_mem _ h a.1 (Sym2.mem_mk_left a.1 b.1))).elim, False.elim⟩
    rw [Set.preimage_union, hT0, Set.empty_union,
      Set.preimage_image_eq F' (Sym2.map.injective embSc.injective)]
  have hBCF : H.IsBrokenCircuitFree ord (T ∪ Sym2.map embSc '' F') := by
    rw [isBrokenCircuitFree_iff_induce_and_induce_compl H ord hsplit, hpreS, hpreSc]
    exact ⟨hT.isBrokenCircuitFree.induce S, hF'⟩
  have hwalk_S : ∀ {a b : V} (p : (SimpleGraph.fromEdgeSet (T ∪ Sym2.map embSc '' F')).Walk a b),
      a ∈ S → b ∈ S := by
    intro a b p ha; induction p with
    | nil => exact ha
    | @cons x y _ hadj q ih =>
      refine ih ?_
      rcases hsplit s(x, y) hadj.1 with h1 | h2
      · exact h1 y (Sym2.mem_mk_right x y)
      · exact False.elim (h2 x (Sym2.mem_mk_left x y) ha)
  have hcomp : compEdgesAt u (T ∪ Sym2.map embSc '' F') = T := by
    ext e; refine ⟨fun ⟨he, w, hw, ⟨p⟩⟩ ↦ ?_, fun heT ↦ ⟨Or.inl heT, ?_⟩⟩
    · have hwS : w ∈ S := hwalk_S p (self_mem_rootedTreeVerts u T)
      exact he.resolve_right fun heF' ↦ hF'_mem e heF' w hw hwS
    · induction e using Sym2.ind with | _ a b =>
      exact ⟨a, Sym2.mem_mk_left a b,
        (mem_rootedTreeVerts_iff.mp (hT_mem s(a, b) heT a (Sym2.mem_mk_left a b))).mono
          (fromEdgeSet_mono Set.subset_union_left)⟩
  exact ⟨hBCF, hdisj, hcomp, hpreSc⟩

/-- Unconditional vertex-component expansion of `SimpleGraph.forestPolynomial`: for any finite
graph `H`, edge linear order `ord`, and root vertex `u`, `H.forestPolynomial` expands over BCF
rooted trees `T` at `u`. -/
theorem forestPolynomial_eq_finsum_bcfRootedTree [Finite V] (H : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) (u : V) :
    H.forestPolynomial =
      ∑ᶠ T : {T : Set (Sym2 V) // IsBCFRootedTreeAt H ord u T},
        Polynomial.X ^ (T : Set (Sym2 V)).ncard *
          (H.induce (rootedTreeVerts u (T : Set (Sym2 V)))ᶜ).forestPolynomial := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let TreeType := {T : Set (Sym2 V) // IsBCFRootedTreeAt H ord u T}
  let CompBCF (T : TreeType) := {F' : Set (Sym2 ((rootedTreeVerts u T.1)ᶜ : Set V)) //
    (H.induce (rootedTreeVerts u T.1)ᶜ).IsBrokenCircuitFree
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T.1)ᶜ))) F'}
  let ForestType := {F : Set (Sym2 V) // H.IsBrokenCircuitFree ord F}
  let _ : Fintype ForestType := Fintype.ofFinite _
  let _ : Fintype TreeType := Fintype.ofFinite _
  let _ (T : TreeType) : Fintype (CompBCF T) := Fintype.ofFinite _
  have hsplit_edge : ∀ (F : ForestType) {e : Sym2 V}, e ∈ F.1 →
      (∀ x ∈ e, x ∈ rootedTreeVerts u (compEdgesAt u F.1)) ∨
        (∀ x ∈ e, x ∉ rootedTreeVerts u (compEdgesAt u F.1)) := by
    intro F e he; induction e using Sym2.ind with | _ a b =>
    have hadj : (SimpleGraph.fromEdgeSet F.1).Adj a b :=
      ⟨he, (H.mem_edgeSet.mp (F.2.subset_edgeSet he)).ne⟩
    rw [rootedTreeVerts_compEdgesAt F.2.subset_edgeSet u]
    by_cases ha : (SimpleGraph.fromEdgeSet F.1).Reachable u a
    · refine Or.inl fun x hx ↦ ?_
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha
      · exact ha.trans hadj.reachable
    · refine Or.inr fun x hx hrx ↦ ha ?_
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hrx
      · exact hrx.trans hadj.symm.reachable
  let joinFn (p : Σ T : TreeType, CompBCF T) : ForestType :=
    ⟨p.1.1 ∪ Sym2.map (Function.Embedding.subtype (· ∈ (rootedTreeVerts u p.1.1)ᶜ)) '' p.2.1,
      (bcf_union_compl_image p.1.2 p.2.2).1⟩
  have hbij : Function.Bijective joinFn := by
    refine ⟨fun ⟨⟨T₁, hT₁⟩, ⟨F₁, hF₁⟩⟩ ⟨⟨T₂, hT₂⟩, ⟨F₂, hF₂⟩⟩ h ↦ ?_, fun F ↦ ?_⟩
    · have hval : T₁ ∪ Sym2.map (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T₁)ᶜ)) '' F₁ =
          T₂ ∪ Sym2.map (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T₂)ᶜ)) '' F₂ :=
        congrArg Subtype.val h
      obtain ⟨_, _, hcomp₁, hpre₁⟩ := bcf_union_compl_image hT₁ hF₁
      obtain ⟨_, _, hcomp₂, hpre₂⟩ := bcf_union_compl_image hT₂ hF₂
      have hT_eq : T₁ = T₂ := hcomp₁.symm.trans ((congrArg (compEdgesAt u) hval).trans hcomp₂)
      subst hT_eq
      have hF_eq : F₁ = F₂ := hpre₁.symm.trans ((congrArg _ hval).trans hpre₂)
      subst hF_eq; rfl
    · refine ⟨⟨⟨compEdgesAt u F.1, isBCFRootedTreeAt_compEdgesAt F.2 u⟩,
        ⟨Sym2.map (Function.Embedding.subtype _) ⁻¹' F.1, F.2.induce _⟩⟩, ?_⟩
      ext e; dsimp [joinFn]; refine ⟨fun h ↦ ?_, fun he ↦ ?_⟩
      · rcases h with h1 | ⟨e₀, he₀, rfl⟩
        · exact h1.1
        · exact he₀
      · rcases hsplit_edge F he with hS | hSc
        · refine Or.inl ⟨he, ?_⟩
          induction e using Sym2.ind with | _ a b =>
          have ha := hS a (Sym2.mem_mk_left a b)
          rw [rootedTreeVerts_compEdgesAt F.2.subset_edgeSet u] at ha
          exact ⟨a, Sym2.mem_mk_left a b, ha⟩
        · refine Or.inr ?_
          induction e using Sym2.ind with | _ a b =>
          exact ⟨s(⟨a, hSc a (Sym2.mem_mk_left a b)⟩, ⟨b, hSc b (Sym2.mem_mk_right a b)⟩),
            he, rfl⟩
  let eqv : (Σ T : TreeType, CompBCF T) ≃ ForestType := Equiv.ofBijective joinFn hbij
  rw [← H.bcfPolynomial_eq_forestPolynomial ord, bcfPolynomial_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hrhs : ∀ T : TreeType,
      Polynomial.X ^ (T : Set (Sym2 V)).ncard *
          (H.induce (rootedTreeVerts u (T : Set (Sym2 V)))ᶜ).forestPolynomial =
        ∑ F' : CompBCF T, Polynomial.X ^ T.1.ncard * Polynomial.X ^ F'.1.ncard := by
    intro T
    let ord_c := comapEdgeLinearOrder ord
      (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T.1)ᶜ))
    rw [← (H.induce (rootedTreeVerts u T.1)ᶜ).bcfPolynomial_eq_forestPolynomial ord_c,
      bcfPolynomial_def, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun T _ ↦ hrhs T,
    (Fintype.sum_sigma (f := fun p : Σ T : TreeType, CompBCF T ↦
      Polynomial.X ^ p.1.1.ncard * Polynomial.X ^ p.2.1.ncard)).symm,
    ← eqv.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨_, hdisj, _, _⟩ := bcf_union_compl_image p.1.2 p.2.2
  have hncard : (eqv p).1.ncard = p.1.1.ncard + p.2.1.ncard := by
    change (p.1.1 ∪
      Sym2.map (Function.Embedding.subtype (· ∈ (rootedTreeVerts u p.1.1)ᶜ)) '' p.2.1).ncard = _
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective (Function.Embedding.subtype _).injective)]
  change Polynomial.X ^ (eqv p).1.ncard = Polynomial.X ^ p.1.1.ncard * Polynomial.X ^ p.2.1.ncard
  rw [hncard, pow_add]

/-- Evaluated form of `forestPolynomial_eq_finsum_bcfRootedTree` over any commutative ring `R`. -/
theorem aeval_forestPolynomial_eq_finsum_bcfRootedTree {R : Type*} [Finite V] [CommRing R]
    (H : SimpleGraph V) (ord : LinearOrder (Sym2 V)) (u : V) (z : R) :
    Polynomial.aeval z H.forestPolynomial =
      ∑ᶠ T : {T : Set (Sym2 V) // IsBCFRootedTreeAt H ord u T},
        z ^ (T : Set (Sym2 V)).ncard * Polynomial.aeval z
          (H.induce (rootedTreeVerts u (T : Set (Sym2 V)))ᶜ).forestPolynomial := by
  let _ : Fintype {T : Set (Sym2 V) // IsBCFRootedTreeAt H ord u T} := Fintype.ofFinite _
  rw [forestPolynomial_eq_finsum_bcfRootedTree H ord u, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp

end BCFRootedTrees

/-! ### 2. Contraction and Difference Recurrences -/

section ContractionRecurrence

variable {V : Type*}

/-- Deleting an edge `s(u, v)` with `u ∈ S` does not alter the induced subgraph on `Sᶜ`. -/
theorem induce_deleteEdges_singleton_compl_of_mem {G : SimpleGraph V} {u v : V} {S : Set V}
    (hu : u ∈ S) : (G.deleteEdges {s(u, v)}).induce Sᶜ = G.induce Sᶜ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦
    (Sym2.eq_iff.mp heq).elim (fun ⟨hau, _⟩ ↦ ha (hau ▸ hu)) (fun ⟨_, hbu⟩ ↦ hb (hbu ▸ hu))⟩⟩

private lemma exists_other_incident_edge_of_internal {H : SimpleGraph V} {x y : V}
    (p : H.Walk x y) (hnd : p.edges.Nodup) {v : V} (hvx : v ≠ x) (hvy : v ≠ y)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ p.edges) (hv₀ : v ∈ e₀) :
    ∃ f ∈ p.edges, f ≠ e₀ ∧ v ∈ f := by
  induction p with
  | nil => simp at he₀
  | @cons a b _ hadj q ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he₀
    rcases he₀ with rfl | he₀q
    · have hbv : b = v := ((Sym2.mem_iff.mp hv₀).resolve_left hvx).symm
      subst hbv
      cases q with
      | nil => exact False.elim (hvy rfl)
      | @cons _ c _ _ r =>
        refine ⟨s(b, c), by simp, fun heq ↦ hnd.1 (by simp [heq]), Sym2.mem_mk_left b c⟩
    · by_cases hbv : b = v
      · subst hbv
        exact ⟨s(a, b), by simp, fun heq ↦ hnd.1 (heq ▸ he₀q), Sym2.mem_mk_right a b⟩
      · obtain ⟨f, hfq, hfne, hvf⟩ := ih hnd.2 (Ne.symm hbv) hvy he₀q
        exact ⟨f, List.mem_cons_of_mem _ hfq, hfne, hvf⟩

private lemma walk_parity_single_cross {H : SimpleGraph V} {S : Set V} {e₀ : Sym2 V}
    (hcross : ∀ e ∈ H.edgeSet, e ≠ e₀ → (∀ x ∈ e, x ∈ S) ∨ (∀ x ∈ e, x ∉ S))
    {u v : V} (he₀ : e₀ = s(u, v)) (hu : u ∈ S) (hv : v ∉ S)
    {x y : V} (p : H.Walk x y) (hnd : p.edges.Nodup) :
    (e₀ ∈ p.edges → ((x ∈ S) ↔ (y ∉ S))) ∧ (e₀ ∉ p.edges → ((x ∈ S) ↔ (y ∈ S))) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    have ⟨ih1, ih2⟩ := ih hnd.2
    by_cases hab : s(a, b) = e₀
    · have ha_iff : (a ∈ S) ↔ (b ∉ S) := by
        rw [he₀] at hab
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hu, hv]
        · simp [hu, hv]
      refine ⟨fun _ ↦ ha_iff.trans (ih2 (hab ▸ hnd.1)).not, fun hnot ↦ ?_⟩
      exact False.elim (hnot (hab ▸ List.mem_cons_self))
    · have ha_iff : (a ∈ S) ↔ (b ∈ S) := by
        rcases hcross s(a, b) (H.mem_edgeSet.mpr hadj) hab with h1 | h2
        · simp [h1 a (Sym2.mem_mk_left a b), h1 b (Sym2.mem_mk_right a b)]
        · simp [h2 a (Sym2.mem_mk_left a b), h2 b (Sym2.mem_mk_right a b)]
      refine ⟨fun hm ↦ ha_iff.trans (ih1 ((List.mem_cons.mp hm).resolve_left (Ne.symm hab))),
        fun hnot ↦ ha_iff.trans (ih2 fun hmq ↦ hnot (List.mem_cons_of_mem _ hmq))⟩

private lemma bcf_mem_min_decomp {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)} {u v : V}
    (hadj : G.Adj u v) (hmin : ∀ f ∈ G.edgeSet, ord.le s(u, v) f)
    (hmax : ∀ ⦃f g : Sym2 V⦄, f ∈ G.edgeSet → f ≠ s(u, v) → v ∈ f → g ∈ G.edgeSet → v ∉ g →
      ord.lt g f) :
    let G' := G.deleteEdges {s(u, v)}
    (∀ {F : Set (Sym2 V)}, G.IsBrokenCircuitFree ord F → s(u, v) ∈ F →
      IsBCFRootedTreeAt G' ord u (compEdgesAt u (F \ {s(u, v)})) ∧
        Disjoint (rootedTreeVerts u (compEdgesAt u (F \ {s(u, v)}))) (G'.neighborSet v) ∧
        (G.induce (rootedTreeVerts u (compEdgesAt u (F \ {s(u, v)})))ᶜ).IsBrokenCircuitFree
          (comapEdgeLinearOrder ord (Function.Embedding.subtype _))
          (Sym2.map (Function.Embedding.subtype _) ⁻¹' (F \ {s(u, v)}))) ∧
    (∀ {T : Set (Sym2 V)} {F' : Set (Sym2 ((rootedTreeVerts u T)ᶜ : Set V))},
      IsBCFRootedTreeAt G' ord u T → Disjoint (rootedTreeVerts u T) (G'.neighborSet v) →
      (G.induce (rootedTreeVerts u T)ᶜ).IsBrokenCircuitFree
        (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) F' →
      let embSc := Function.Embedding.subtype (· ∈ (rootedTreeVerts u T)ᶜ)
      let F₀ := T ∪ Sym2.map embSc '' F'
      G.IsBrokenCircuitFree ord (insert s(u, v) F₀) ∧ s(u, v) ∉ F₀) := by
  intro G'
  refine ⟨fun {F} hF huvF ↦ ?_, fun {T F'} hT hdisj hF' ↦ ?_⟩
  · let F₀ := F \ {s(u, v)}
    have hF₀_sub : F₀ ⊆ G'.edgeSet := by
      intro f hf; rw [edgeSet_deleteEdges]
      exact ⟨hF.subset_edgeSet hf.1, hf.2⟩
    have hF₀_bcf : G'.IsBrokenCircuitFree ord F₀ :=
      (hF.mono_subset Set.sdiff_subset).of_le (G.deleteEdges_le _) hF₀_sub
    have hTu : IsBCFRootedTreeAt G' ord u (compEdgesAt u F₀) :=
      isBCFRootedTreeAt_compEdgesAt hF₀_bcf u
    let S := rootedTreeVerts u (compEdgesAt u F₀)
    have hnreach_uv : ¬ (SimpleGraph.fromEdgeSet F₀).Reachable u v := by
      intro hreach; classical
      obtain ⟨q, hq⟩ := hreach.exists_isPath
      let qF : (SimpleGraph.fromEdgeSet F).Walk u v :=
        q.mapLe (fromEdgeSet_mono (Set.sdiff_subset : F₀ ⊆ F))
      have hqF : qF.IsPath := hq.mapLe _
      have hadjF : (SimpleGraph.fromEdgeSet F).Adj v u := by
        rw [fromEdgeSet_adj, Sym2.eq_swap]; exact ⟨huvF, hadj.symm.ne⟩
      have hnot_e : s(v, u) ∉ qF.edges := by
        rw [Walk.edges_mapLe_eq_edges]; intro hm
        have hed := q.edges_subset_edgeSet hm
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hed
        have heq' : s(v, u) = s(u, v) := Sym2.eq_swap
        exact hed.1.2 (Set.mem_singleton_iff.mpr heq')
      exact hF.isAcyclic (Walk.cons hadjF qF) ((Walk.cons_isCycle_iff qF hadjF).mpr ⟨hqF, hnot_e⟩)
    have hv_notS : v ∉ S := by
      rwa [show S = {x | (SimpleGraph.fromEdgeSet F₀).Reachable u x} from
        rootedTreeVerts_compEdgesAt hF₀_sub u]
    have hdisj : Disjoint S (G'.neighborSet v) := by
      rw [Set.disjoint_left]; intro w hwS hwN
      have hadj_vw : G'.Adj v w := hwN
      obtain ⟨hadjG_vw, hne_vw⟩ := deleteEdges_adj.mp hadj_vw
      have hnotF_vw : s(v, w) ∉ F := fun hm ↦ by
        have hadj₀ : (SimpleGraph.fromEdgeSet F₀).Adj v w := by
          rw [fromEdgeSet_adj]; exact ⟨⟨hm, hne_vw⟩, hadjG_vw.ne⟩
        exact hnreach_uv (((reachable_compEdgesAt_iff hF₀_sub u w).mp hwS).trans
          hadj₀.reachable.symm)
      classical
      obtain ⟨p, hp⟩ := hwS.exists_isPath
      let pF : (SimpleGraph.fromEdgeSet F).Walk u w := p.mapLe (fromEdgeSet_mono
        ((compEdgesAt_subset u F₀).trans Set.sdiff_subset))
      have hpF : pF.IsPath := hp.mapLe _
      have hv_not_supp : v ∉ pF.support := by
        rw [Walk.support_mapLe_eq_support]; intro hm
        exact hv_notS (walk_reachable_mem_support p hm)
      have hadjF_vu : (SimpleGraph.fromEdgeSet F).Adj v u := by
        rw [fromEdgeSet_adj, Sym2.eq_swap]; exact ⟨huvF, hadj.symm.ne⟩
      let q : (SimpleGraph.fromEdgeSet F).Walk v w := Walk.cons hadjF_vu pF
      have hq : q.IsPath := hpF.cons hv_not_supp
      obtain ⟨h, hhq, hlt⟩ :=
        ((isBrokenCircuitFree_iff_isAcyclic_and_path G ord F).mp hF).2.2 hadjG_vw hnotF_vw q hq
      rw [Walk.edges_cons, List.mem_cons] at hhq
      rcases hhq with rfl | hhp
      · have hle := hmin s(v, w) (G.mem_edgeSet.mpr hadjG_vw)
        rw [Sym2.eq_swap (a := v) (b := u)] at hlt
        exact @not_lt_of_ge _ ord.toPreorder _ _ hle hlt
      · rw [Walk.edges_mapLe_eq_edges] at hhp
        have hed := p.edges_subset_edgeSet hhp
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hed
        have he'T : h ∈ compEdgesAt u F₀ := hed.1
        have hv_not_h : v ∉ h := fun hvh ↦
          hv_notS (hTu.isRootedTreeAt.reachable_of_mem_edge he'T hvh)
        have hlt' := hmax (G.mem_edgeSet.mpr hadjG_vw) hne_vw (Sym2.mem_mk_left v w)
          (hF.subset_edgeSet he'T.1.1) hv_not_h
        exact @lt_asymm _ ord.toPreorder _ _ hlt hlt'
    have hind_eq : G'.induce Sᶜ = G.induce Sᶜ :=
      induce_deleteEdges_singleton_compl_of_mem (self_mem_rootedTreeVerts u _)
    exact ⟨hTu, hdisj, hind_eq ▸ hF₀_bcf.induce Sᶜ⟩
  · intro embSc F₀
    let S := rootedTreeVerts u T
    have hind_eq : G'.induce Sᶜ = G.induce Sᶜ :=
      induce_deleteEdges_singleton_compl_of_mem (self_mem_rootedTreeVerts u T)
    have hF'_G' : (G'.induce Sᶜ).IsBrokenCircuitFree
        (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ Sᶜ))) F' := by
      rwa [hind_eq]
    obtain ⟨hF₀_bcf, _, _, _⟩ := bcf_union_compl_image hT hF'_G'
    have huv_notF₀ : s(u, v) ∉ F₀ := fun hm ↦
      (edgeSet_deleteEdges (s := {s(u, v)}) ▸ hF₀_bcf.subset_edgeSet hm).2 rfl
    have hv_notS : v ∉ S := by
      rintro ⟨p⟩
      cases p.reverse with
      | nil => exact hadj.ne rfl
      | @cons _ w _ hadj_vw _ =>
        have hwS : w ∈ S := hT.isRootedTreeAt.reachable_of_mem_edge hadj_vw.1
          (Sym2.mem_mk_right v w)
        have hwN : w ∈ G'.neighborSet v := G'.mem_edgeSet.mp (hT.subset_edgeSet hadj_vw.1)
        exact Set.disjoint_left.mp hdisj hwS hwN
    have hsplit₀ : ∀ e ∈ F₀, (∀ x ∈ e, x ∈ S) ∨ (∀ x ∈ e, x ∉ S) := by
      intro e he; rcases he with heT | ⟨e₀, _, rfl⟩
      · exact Or.inl fun x hx ↦ hT.isRootedTreeAt.reachable_of_mem_edge heT hx
      · refine Or.inr fun x hx ↦ ?_
        induction e₀ using Sym2.ind with | _ a b =>
        exact (Sym2.mem_iff.mp hx).elim (· ▸ a.2) (· ▸ b.2)
    have hnreach_uv : ¬ (SimpleGraph.fromEdgeSet F₀).Reachable u v := by
      rintro ⟨p⟩
      have hwalk : ∀ {a b : V} (q : (SimpleGraph.fromEdgeSet F₀).Walk a b), a ∈ S → b ∈ S := by
        intro a b q ha; induction q with
        | nil => exact ha
        | @cons x y _ hxy r ih =>
          exact ih ((hsplit₀ s(x, y) hxy.1).elim (fun h1 ↦ h1 y (Sym2.mem_mk_right x y))
            fun h2 ↦ False.elim (h2 x (Sym2.mem_mk_left x y) ha))
      exact hv_notS (hwalk p (self_mem_rootedTreeVerts u T))
    have hsubG : insert s(u, v) F₀ ⊆ G.edgeSet := Set.insert_subset (G.mem_edgeSet.mpr hadj)
      (hF₀_bcf.subset_edgeSet.trans (edgeSet_mono (G.deleteEdges_le _)))
    have hsup : SimpleGraph.fromEdgeSet (insert s(u, v) F₀) =
        SimpleGraph.fromEdgeSet F₀ ⊔ SimpleGraph.edge u v := by
      ext a b; simp only [fromEdgeSet_adj, sup_adj, edge_adj, Set.mem_insert_iff, Sym2.eq_iff]
      tauto
    have hAcyc : (SimpleGraph.fromEdgeSet (insert s(u, v) F₀)).IsAcyclic := by
      rw [hsup]; exact hF₀_bcf.isAcyclic.sup_edge_of_not_reachable hnreach_uv
    refine ⟨(isBrokenCircuitFree_iff_isAcyclic_and_path G ord _).mpr ⟨hsubG, hAcyc, ?_⟩, huv_notF₀⟩
    intro x y hadj_xy hnotF p hp
    have hne_xy : s(x, y) ≠ s(u, v) := fun heq ↦ hnotF (heq ▸ Set.mem_insert _ _)
    have hadj'_xy : G'.Adj x y := deleteEdges_adj.mpr ⟨hadj_xy, Set.notMem_singleton_iff.mpr hne_xy⟩
    have hnotF₀_xy : s(x, y) ∉ F₀ := fun hm ↦ hnotF (Set.mem_insert_of_mem _ hm)
    by_cases huv_p : s(u, v) ∈ p.edges
    · have hcross : ∀ e ∈ (SimpleGraph.fromEdgeSet (insert s(u, v) F₀)).edgeSet,
          e ≠ s(u, v) → (∀ z ∈ e, z ∈ S) ∨ (∀ z ∈ e, z ∉ S) := by
        intro e he hne
        rw [SimpleGraph.edgeSet_fromEdgeSet] at he
        exact hsplit₀ e (he.1.resolve_left hne)
      have hx_iff := (walk_parity_single_cross hcross rfl (self_mem_rootedTreeVerts u T)
        hv_notS p hp.edges_nodup).1 huv_p
      have hv_not_xy : v ∉ s(x, y) := by
        intro hv_mem; rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
        · have hyS : y ∈ S := by by_contra hyS; exact hv_notS (hx_iff.mpr hyS)
          exact Set.disjoint_left.mp hdisj hyS hadj'_xy
        · have hxS : x ∈ S := hx_iff.mpr hv_notS
          exact Set.disjoint_left.mp hdisj hxS hadj'_xy.symm
      obtain ⟨f, hfp, hfne, hvf⟩ := exists_other_incident_edge_of_internal p hp.edges_nodup
        (fun hvx ↦ by subst hvx; exact hv_not_xy (Sym2.mem_mk_left v y))
        (fun hvy ↦ by subst hvy; exact hv_not_xy (Sym2.mem_mk_right x v))
        huv_p (Sym2.mem_mk_right u v)
      have hfG : f ∈ G.edgeSet := by
        have hed := p.edges_subset_edgeSet hfp
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hed; exact hsubG hed.1
      exact ⟨f, hfp, hmax hfG hfne hvf (G.mem_edgeSet.mpr hadj_xy) hv_not_xy⟩
    · have hp_mem : ∀ f, f ∈ p.edges → f ∈ (SimpleGraph.fromEdgeSet F₀).edgeSet := by
        intro f hf; have hed := p.edges_subset_edgeSet hf
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hed ⊢
        exact ⟨hed.1.resolve_left fun heq ↦ huv_p (heq ▸ hf), hed.2⟩
      obtain ⟨h, hhp, hlt⟩ :=
        ((isBrokenCircuitFree_iff_isAcyclic_and_path G' ord F₀).mp hF₀_bcf).2.2 hadj'_xy hnotF₀_xy
          (p.transfer _ hp_mem) (hp.transfer _)
      rw [Walk.edges_transfer] at hhp; exact ⟨h, hhp, hlt⟩

/-- Contraction recurrence for `SimpleGraph.forestPolynomial`: if `s(u, v)` is the smallest edge of
`G` under `ord` and every other edge incident to `v` is strictly larger than every edge not
incident to `v`, then `(G.contractEdge s(u, v)).forestPolynomial` sums over BCF rooted trees `T` at
`u` in `G \ {s(u, v)}` disjoint from the neighborhood of `v` in `G \ {s(u, v)}`. -/
theorem forestPolynomial_contractEdge_eq_finsum_bcfRootedTree [Finite V] (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) {u v : V} (hadj : G.Adj u v)
    (hmin : ∀ f ∈ G.edgeSet, ord.le s(u, v) f)
    (hmax : ∀ ⦃f g : Sym2 V⦄, f ∈ G.edgeSet → f ≠ s(u, v) → v ∈ f → g ∈ G.edgeSet → v ∉ g →
      ord.lt g f) :
    (G.contractEdge s(u, v)).forestPolynomial =
      ∑ᶠ T : {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T ∧
        Disjoint (rootedTreeVerts u T) ((G.deleteEdges {s(u, v)}).neighborSet v)},
        Polynomial.X ^ (T : Set (Sym2 V)).ncard *
          (G.induce (rootedTreeVerts u (T : Set (Sym2 V)))ᶜ).forestPolynomial := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := G.deleteEdges {s(u, v)}
  obtain ⟨hfwd, hbwd⟩ := bcf_mem_min_decomp hadj hmin hmax
  let GoodTree := {T : Set (Sym2 V) // IsBCFRootedTreeAt G' ord u T ∧
    Disjoint (rootedTreeVerts u T) (G'.neighborSet v)}
  let CompBCF (T : GoodTree) := {F' : Set (Sym2 ((rootedTreeVerts u T.1)ᶜ : Set V)) //
    (G.induce (rootedTreeVerts u T.1)ᶜ).IsBrokenCircuitFree
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T.1)ᶜ))) F'}
  let MemBCF := {F : Set (Sym2 V) // G.IsBrokenCircuitFree ord F ∧ s(u, v) ∈ (F : Set (Sym2 V))}
  let _ : Fintype MemBCF := Fintype.ofFinite _
  let _ : Fintype GoodTree := Fintype.ofFinite _
  let _ (T : GoodTree) : Fintype (CompBCF T) := Fintype.ofFinite _
  have hsplit_F₀ : ∀ (F : MemBCF) {e : Sym2 V}, e ∈ F.1 \ {s(u, v)} →
      (∀ x ∈ e, x ∈ rootedTreeVerts u (compEdgesAt u (F.1 \ {s(u, v)}))) ∨
        (∀ x ∈ e, x ∉ rootedTreeVerts u (compEdgesAt u (F.1 \ {s(u, v)}))) := by
    intro F e he; induction e using Sym2.ind with | _ a b =>
    have hsub : F.1 \ {s(u, v)} ⊆ G'.edgeSet := fun f hf ↦ by
      rw [edgeSet_deleteEdges]; exact ⟨F.2.1.subset_edgeSet hf.1, hf.2⟩
    have hadj₀ : (SimpleGraph.fromEdgeSet (F.1 \ {s(u, v)})).Adj a b :=
      ⟨he, (G.mem_edgeSet.mp (F.2.1.subset_edgeSet he.1)).ne⟩
    rw [rootedTreeVerts_compEdgesAt hsub u]
    by_cases ha : (SimpleGraph.fromEdgeSet (F.1 \ {s(u, v)})).Reachable u a
    · refine Or.inl fun x hx ↦ ?_
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha
      · exact ha.trans hadj₀.reachable
    · refine Or.inr fun x hx hrx ↦ ha ?_
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hrx
      · exact hrx.trans hadj₀.symm.reachable
  let joinFn (p : Σ T : GoodTree, CompBCF T) : MemBCF :=
    ⟨insert s(u, v) (p.1.1 ∪
      Sym2.map (Function.Embedding.subtype (· ∈ (rootedTreeVerts u p.1.1)ᶜ)) '' p.2.1),
      (hbwd p.1.2.1 p.1.2.2 p.2.2).1, Set.mem_insert _ _⟩
  have hbij : Function.Bijective joinFn := by
    refine ⟨fun ⟨⟨T₁, hT₁⟩, ⟨F₁, hF₁⟩⟩ ⟨⟨T₂, hT₂⟩, ⟨F₂, hF₂⟩⟩ h ↦ ?_, fun F ↦ ?_⟩
    · have hval₀ :
          T₁ ∪ Sym2.map (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T₁)ᶜ)) '' F₁ =
          T₂ ∪ Sym2.map (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T₂)ᶜ)) '' F₂ := by
        have hv := congrArg (fun S : Set (Sym2 V) ↦ S \ {s(u, v)}) (congrArg Subtype.val h)
        dsimp only [joinFn] at hv
        rwa [Set.insert_sdiff_self_of_notMem (hbwd hT₁.1 hT₁.2 hF₁).2,
          Set.insert_sdiff_self_of_notMem (hbwd hT₂.1 hT₂.2 hF₂).2] at hv
      have hF₁' : (G'.induce (rootedTreeVerts u T₁)ᶜ).IsBrokenCircuitFree
          (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) F₁ := by
        rwa [induce_deleteEdges_singleton_compl_of_mem (self_mem_rootedTreeVerts u T₁)]
      have hF₂' : (G'.induce (rootedTreeVerts u T₂)ᶜ).IsBrokenCircuitFree
          (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) F₂ := by
        rwa [induce_deleteEdges_singleton_compl_of_mem (self_mem_rootedTreeVerts u T₂)]
      obtain ⟨_, _, hcomp₁, hpre₁⟩ := bcf_union_compl_image hT₁.1 hF₁'
      obtain ⟨_, _, hcomp₂, hpre₂⟩ := bcf_union_compl_image hT₂.1 hF₂'
      have hT_eq : T₁ = T₂ := hcomp₁.symm.trans ((congrArg (compEdgesAt u) hval₀).trans hcomp₂)
      subst hT_eq
      have hF_eq : F₁ = F₂ := hpre₁.symm.trans ((congrArg _ hval₀).trans hpre₂)
      subst hF_eq; rfl
    · let hd := hfwd F.2.1 F.2.2
      refine ⟨⟨⟨compEdgesAt u (F.1 \ {s(u, v)}), hd.1, hd.2.1⟩,
        ⟨Sym2.map (Function.Embedding.subtype _) ⁻¹' (F.1 \ {s(u, v)}), hd.2.2⟩⟩, ?_⟩
      ext e; dsimp [joinFn]; refine ⟨fun h ↦ ?_, fun he ↦ ?_⟩
      · rcases h with rfl | h1 | ⟨e₀, he₀, rfl⟩
        · exact F.2.2
        · exact h1.1.1
        · exact he₀.1
      · by_cases heuv : e = s(u, v)
        · exact Or.inl heuv
        · have he₀ : e ∈ F.1 \ {s(u, v)} := ⟨he, heuv⟩
          rcases hsplit_F₀ F he₀ with hS | hSc
          · refine Or.inr (Or.inl ⟨he₀, ?_⟩)
            induction e using Sym2.ind with | _ a b =>
            have hsub : F.1 \ {s(u, v)} ⊆ G'.edgeSet := fun f hf ↦ by
              rw [edgeSet_deleteEdges]; exact ⟨F.2.1.subset_edgeSet hf.1, hf.2⟩
            have ha := hS a (Sym2.mem_mk_left a b)
            rw [rootedTreeVerts_compEdgesAt hsub u] at ha
            exact ⟨a, Sym2.mem_mk_left a b, ha⟩
          · refine Or.inr (Or.inr ?_)
            induction e using Sym2.ind with | _ a b =>
            exact ⟨s(⟨a, hSc a (Sym2.mem_mk_left a b)⟩, ⟨b, hSc b (Sym2.mem_mk_right a b)⟩),
              he₀, rfl⟩
  let eqv : (Σ T : GoodTree, CompBCF T) ≃ MemBCF := Equiv.ofBijective joinFn hbij
  rw [G.forestPolynomial_contractEdge_eq_finsum_isBrokenCircuitFree_mem ord
      (G.mem_edgeSet.mpr hadj) hmin, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hrhs : ∀ T : GoodTree,
      Polynomial.X ^ (T : Set (Sym2 V)).ncard *
          (G.induce (rootedTreeVerts u (T : Set (Sym2 V)))ᶜ).forestPolynomial =
        ∑ F' : CompBCF T, Polynomial.X ^ T.1.ncard * Polynomial.X ^ F'.1.ncard := by
    intro T
    let ord_c := comapEdgeLinearOrder ord
      (Function.Embedding.subtype (· ∈ (rootedTreeVerts u T.1)ᶜ))
    rw [← (G.induce (rootedTreeVerts u T.1)ᶜ).bcfPolynomial_eq_forestPolynomial ord_c,
      bcfPolynomial_def, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun T _ ↦ hrhs T,
    (Fintype.sum_sigma (f := fun p : Σ T : GoodTree, CompBCF T ↦
      Polynomial.X ^ p.1.1.ncard * Polynomial.X ^ p.2.1.ncard)).symm,
    ← eqv.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp2 : (G'.induce (rootedTreeVerts u p.1.1)ᶜ).IsBrokenCircuitFree
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (rootedTreeVerts u p.1.1)ᶜ)))
      p.2.1 := by
    rw [induce_deleteEdges_singleton_compl_of_mem (self_mem_rootedTreeVerts u p.1.1)]; exact p.2.2
  obtain ⟨_, hdisj, _, _⟩ := bcf_union_compl_image p.1.2.1 hp2
  have hnotF₀ := (hbwd p.1.2.1 p.1.2.2 p.2.2).2
  have hncard : (eqv p).1.ncard - 1 = p.1.1.ncard + p.2.1.ncard := by
    change (insert s(u, v) (p.1.1 ∪
      Sym2.map (Function.Embedding.subtype (· ∈ (rootedTreeVerts u p.1.1)ᶜ)) '' p.2.1)).ncard -
      1 = _
    rw [Set.ncard_insert_of_notMem hnotF₀ (Set.toFinite _), Nat.add_sub_cancel,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective (Function.Embedding.subtype _).injective)]
  change Polynomial.X ^ ((eqv p).1.ncard - 1) =
    Polynomial.X ^ p.1.1.ncard * Polynomial.X ^ p.2.1.ncard
  rw [hncard, pow_add]

/-- Evaluated form of `forestPolynomial_contractEdge_eq_finsum_bcfRootedTree` over any commutative
ring `R`. -/
theorem aeval_forestPolynomial_contractEdge_eq_finsum_bcfRootedTree {R : Type*} [Finite V]
    [CommRing R] (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) {u v : V} (hadj : G.Adj u v)
    (hmin : ∀ f ∈ G.edgeSet, ord.le s(u, v) f)
    (hmax : ∀ ⦃f g : Sym2 V⦄, f ∈ G.edgeSet → f ≠ s(u, v) → v ∈ f → g ∈ G.edgeSet → v ∉ g →
      ord.lt g f) (z : R) :
    Polynomial.aeval z (G.contractEdge s(u, v)).forestPolynomial =
      ∑ᶠ T : {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T ∧
        Disjoint (rootedTreeVerts u T) ((G.deleteEdges {s(u, v)}).neighborSet v)},
        z ^ (T : Set (Sym2 V)).ncard * Polynomial.aeval z
          (G.induce (rootedTreeVerts u (T : Set (Sym2 V)))ᶜ).forestPolynomial := by
  let _ : Fintype {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T ∧
    Disjoint (rootedTreeVerts u T) ((G.deleteEdges {s(u, v)}).neighborSet v)} := Fintype.ofFinite _
  rw [forestPolynomial_contractEdge_eq_finsum_bcfRootedTree G ord hadj hmin hmax,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Difference identity for `(G \ {s(u, v)}).forestPolynomial - (G / s(u, v)).forestPolynomial` as a
sum over BCF rooted trees `T` at `u` in `G \ {s(u, v)}` intersecting the neighborhood of `v`. -/
theorem forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree [Finite V]
    (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) {u v : V} (hadj : G.Adj u v)
    (hmin : ∀ f ∈ G.edgeSet, ord.le s(u, v) f)
    (hmax : ∀ ⦃f g : Sym2 V⦄, f ∈ G.edgeSet → f ≠ s(u, v) → v ∈ f → g ∈ G.edgeSet → v ∉ g →
      ord.lt g f) :
    (G.deleteEdges {s(u, v)}).forestPolynomial - (G.contractEdge s(u, v)).forestPolynomial =
      ∑ᶠ T : {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T ∧
        (rootedTreeVerts u T ∩ (G.deleteEdges {s(u, v)}).neighborSet v).Nonempty},
        Polynomial.X ^ (T : Set (Sym2 V)).ncard *
          (G.induce (rootedTreeVerts u (T : Set (Sym2 V)))ᶜ).forestPolynomial := by
  classical
  let AllTree := {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T}
  let DisjTree := {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T ∧
    Disjoint (rootedTreeVerts u T) ((G.deleteEdges {s(u, v)}).neighborSet v)}
  let InterTree := {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T ∧
    (rootedTreeVerts u T ∩ (G.deleteEdges {s(u, v)}).neighborSet v).Nonempty}
  let _ : Fintype AllTree := Fintype.ofFinite _
  let _ : Fintype DisjTree := Fintype.ofFinite _
  let _ : Fintype InterTree := Fintype.ofFinite _
  let φ (S : Set (Sym2 V)) : Polynomial ℤ :=
    Polynomial.X ^ S.ncard * (G.induce (rootedTreeVerts u S)ᶜ).forestPolynomial
  let eqvSplit : DisjTree ⊕ InterTree ≃ AllTree :=
    { toFun := Sum.elim (fun T ↦ ⟨T.1, T.2.1⟩) (fun T ↦ ⟨T.1, T.2.1⟩)
      invFun := fun T ↦
        if h : Disjoint (rootedTreeVerts u T.1) ((G.deleteEdges {s(u, v)}).neighborSet v) then
          Sum.inl ⟨T.1, T.2, h⟩
        else
          Sum.inr ⟨T.1, T.2, Set.not_disjoint_iff_nonempty_inter.mp h⟩
      left_inv := fun s ↦ by
        rcases s with T | T
        · simp [T.2.2]
        · have hnot : ¬ Disjoint (rootedTreeVerts u T.1)
              ((G.deleteEdges {s(u, v)}).neighborSet v) :=
            Set.not_disjoint_iff_nonempty_inter.mpr T.2.2
          simp [hnot]
      right_inv := fun T ↦ by dsimp; split_ifs <;> rfl }
  rw [forestPolynomial_eq_finsum_bcfRootedTree (G.deleteEdges {s(u, v)}) ord u,
    forestPolynomial_contractEdge_eq_finsum_bcfRootedTree G ord hadj hmin hmax,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hall : (∑ T : AllTree, Polynomial.X ^ T.1.ncard *
        ((G.deleteEdges {s(u, v)}).induce (rootedTreeVerts u T.1)ᶜ).forestPolynomial) =
      ∑ T : AllTree, φ T.1 :=
    Finset.sum_congr rfl fun T _ ↦ by
      dsimp [φ]; rw [induce_deleteEdges_singleton_compl_of_mem (self_mem_rootedTreeVerts u T.1)]
  change (∑ T : AllTree, _) - (∑ T : DisjTree, φ T.1) = ∑ T : InterTree, φ T.1
  rw [hall, ← eqvSplit.sum_comp, Fintype.sum_sum_type]
  change (∑ T : DisjTree, φ T.1) + (∑ T : InterTree, φ T.1) - (∑ T : DisjTree, φ T.1) =
    ∑ T : InterTree, φ T.1
  exact add_sub_cancel_left _ _

/-- Evaluated form of
`forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree` over any commutative ring
`R`. -/
theorem aeval_forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree
    {R : Type*} [Finite V] [CommRing R] (G : SimpleGraph V) (ord : LinearOrder (Sym2 V))
    {u v : V} (hadj : G.Adj u v) (hmin : ∀ f ∈ G.edgeSet, ord.le s(u, v) f)
    (hmax : ∀ ⦃f g : Sym2 V⦄, f ∈ G.edgeSet → f ≠ s(u, v) → v ∈ f → g ∈ G.edgeSet → v ∉ g →
      ord.lt g f) (z : R) :
    Polynomial.aeval z (G.deleteEdges {s(u, v)}).forestPolynomial -
        Polynomial.aeval z (G.contractEdge s(u, v)).forestPolynomial =
      ∑ᶠ T : {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T ∧
        (rootedTreeVerts u T ∩ (G.deleteEdges {s(u, v)}).neighborSet v).Nonempty},
        z ^ (T : Set (Sym2 V)).ncard * Polynomial.aeval z
          (G.induce (rootedTreeVerts u (T : Set (Sym2 V)))ᶜ).forestPolynomial := by
  let _ : Fintype {T : Set (Sym2 V) // IsBCFRootedTreeAt (G.deleteEdges {s(u, v)}) ord u T ∧
    (rootedTreeVerts u T ∩ (G.deleteEdges {s(u, v)}).neighborSet v).Nonempty} := Fintype.ofFinite _
  rw [← map_sub, forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree G ord hadj
      hmin hmax, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- On any finite vertex type `V` and pair `u, v : V`, there exists a linear order `ord` on
`Sym2 V` under which `s(u, v)` is minimum and every edge `f ≠ s(u, v)` incident to `v` is strictly
greater than every edge not incident to `v`. -/
theorem exists_linearOrder_min_max_incident [Finite V] (u v : V) :
    ∃ ord : LinearOrder (Sym2 V),
      (∀ f : Sym2 V, ord.le s(u, v) f) ∧
      (∀ ⦃f g : Sym2 V⦄, f ≠ s(u, v) → v ∈ f → v ∉ g → ord.lt g f) := by
  classical
  let _ : Fintype (Sym2 V) := Fintype.ofFinite (Sym2 V)
  let N := Fintype.card (Sym2 V)
  let eqv : Sym2 V ≃ Fin N := Fintype.equivFin (Sym2 V)
  let rank (e : Sym2 V) : ℕ := if e = s(u, v) then 0 else if v ∈ e then 2 else 1
  let score (e : Sym2 V) : ℕ := rank e * (N + 1) + (eqv e).1
  have hinj : Function.Injective score := by
    intro e₁ e₂ h; dsimp only [score, rank] at h
    have h1 := (eqv e₁).isLt; have h2 := (eqv e₂).isLt
    have heq : (eqv e₁).1 = (eqv e₂).1 := by split_ifs at h <;> omega
    exact eqv.injective (Fin.ext heq)
  refine ⟨LinearOrder.lift' score hinj, fun f ↦ ?_, fun f g hne hvf hvg ↦ ?_⟩
  · change score s(u, v) ≤ score f
    have hlt := (eqv s(u, v)).isLt
    dsimp only [score, rank]
    simp only [↓reduceIte, zero_mul, zero_add]
    by_cases hf : f = s(u, v)
    · subst hf; simp
    · simp only [hf, ↓reduceIte]; split_ifs <;> omega
  · change score g < score f
    have hg_ne : g ≠ s(u, v) := fun heq ↦ hvg (heq ▸ Sym2.mem_mk_right u v)
    have hlt := (eqv g).isLt
    dsimp only [score, rank]
    simp only [hne, hg_ne, hvf, hvg, ↓reduceIte]; omega

end ContractionRecurrence

end Papers.arxiv_2505_04366
