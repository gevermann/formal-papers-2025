module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2505_04366.StarForests

/-!
# Rooted Star-Forests and Fundamental Expansion Recurrences

Formalization of rooted $\star$-forests $\mathcal{F}^\star_{G, U}$, $\star$-trees
$\mathcal{F}^\star_{G, v}$, combinatorial characterizations, and the fundamental expansion
identities in Section 5 of Ferenc Bencs and Guus Regts,
*Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
(`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

All proofs hold under standard Lean axioms.

## Main declarations

- **Rooted $\star$-forests & $\star$-trees**: `IsStarForestOn`, `IsStarTreeAt`,
  `isStarForestOn_iff_forall_mem_reachable`, `IsStarForestOn.ncard_rootedForestVerts_le`.
- **Combinatorial characterizations**: `isStarTreeAt_iff_of_le`,
  `isStarForestOn_pair_iff_of_not_reachable`.
- **Fundamental expansion identities**:
  `forestPolynomial_eq_finsum_isStarForestOn`,
  `aeval_forestPolynomial_eq_finsum_isStarForestOn`,
  `forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt`,
  `aeval_forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt`.

## Source correspondence

- `\label{sec:claw-free}` (`SubmissionCTrervision.tex:902-906`):
  `IsStarForestOn`, `IsStarTreeAt`.
- `\label{eq:expand U}` (`SubmissionCTrervision.tex:909-911`):
  `forestPolynomial_eq_finsum_isStarForestOn`, `aeval_forestPolynomial_eq_finsum_isStarForestOn`.
- `\label{eq:fundamental recurrence}` (`SubmissionCTrervision.tex:916-918`):
  `forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt`,
  `aeval_forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

/-! ### 1. Rooted Star-Forests and Star-Trees -/

section PredicatesAndCardinality

variable {V : Type*}

/-- An edge set `F` is a **rooted $\star$-forest on `U`** in `(G, linV, ord)`
($F \in \mathcal{F}^\star_{G, U}$) if `F` is a $\star$-forest of `G` and every non-trivial
connected component of `SimpleGraph.fromEdgeSet F` contains at least one vertex of `U`. -/
@[expose] def IsStarForestOn (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (U : Set V) (F : Set (Sym2 V)) : Prop :=
  IsStarForest G linV ord F ∧
    ∀ C : (SimpleGraph.fromEdgeSet F).ConnectedComponent,
      C.supp.Subsingleton ∨ (C.supp ∩ U).Nonempty

lemma isStarForestOn_def (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (U : Set V) (F : Set (Sym2 V)) :
    IsStarForestOn G linV ord U F = (IsStarForest G linV ord F ∧
      ∀ C : (SimpleGraph.fromEdgeSet F).ConnectedComponent,
        C.supp.Subsingleton ∨ (C.supp ∩ U).Nonempty) := by rfl

@[grind =]
lemma isStarForestOn_iff {G : SimpleGraph V} {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)}
    {U : Set V} {F : Set (Sym2 V)} :
    IsStarForestOn G linV ord U F ↔ IsStarForest G linV ord F ∧
      ∀ C : (SimpleGraph.fromEdgeSet F).ConnectedComponent,
        C.supp.Subsingleton ∨ (C.supp ∩ U).Nonempty := by rfl

/-- An edge set `T` is a **$\star$-tree at `v`** (allowing `∅`) in `(G, linV, ord)`
($T \in \mathcal{F}^\star_{G, v} := \mathcal{F}^\star_{G, \{v\}}$). -/
@[expose] def IsStarTreeAt (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (v : V) (T : Set (Sym2 V)) : Prop :=
  IsStarForestOn G linV ord {v} T

lemma isStarTreeAt_def (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (v : V) (T : Set (Sym2 V)) :
    IsStarTreeAt G linV ord v T = IsStarForestOn G linV ord {v} T := by rfl

@[grind =]
lemma isStarTreeAt_iff {G : SimpleGraph V} {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)}
    {v : V} {T : Set (Sym2 V)} :
    IsStarTreeAt G linV ord v T ↔ IsStarForestOn G linV ord {v} T := by rfl

lemma IsStarForestOn.isStarForest {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStarForestOn G linV ord U F) : IsStarForest G linV ord F := h.1

lemma IsStarForestOn.subset_edgeSet {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStarForestOn G linV ord U F) : F ⊆ G.edgeSet := h.1.subset_edgeSet

lemma IsStarForestOn.isAcyclic {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStarForestOn G linV ord U F) : (SimpleGraph.fromEdgeSet F).IsAcyclic := h.1.isAcyclic

lemma IsStarForestOn.edgeSet_fromEdgeSet {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStarForestOn G linV ord U F) : (SimpleGraph.fromEdgeSet F).edgeSet = F :=
  h.1.edgeSet_fromEdgeSet

lemma IsStarForestOn.fromEdgeSet_le {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStarForestOn G linV ord U F) : SimpleGraph.fromEdgeSet F ≤ G := h.1.fromEdgeSet_le

@[simp]
lemma isStarForestOn_empty (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (U : Set V) : IsStarForestOn G linV ord U ∅ := by
  refine ⟨isStarForest_empty G linV ord, fun C ↦ Or.inl fun a ha b hb ↦ ?_⟩
  have hab : (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 V))).connectedComponentMk a =
      (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 V))).connectedComponentMk b := ha.trans hb.symm
  simpa using ConnectedComponent.exact hab

@[simp]
lemma isStarTreeAt_empty (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (v : V) : IsStarTreeAt G linV ord v ∅ :=
  isStarForestOn_empty G linV ord {v}

/-- Edge-reachability characterization of `IsStarForestOn`: every non-trivial component of
`SimpleGraph.fromEdgeSet F` meets `U` iff every edge `e ∈ F` has an endpoint reachable from `U`. -/
theorem isStarForestOn_iff_forall_mem_reachable {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {U : Set V} {F : Set (Sym2 V)} :
    IsStarForestOn G linV ord U F ↔ IsStarForest G linV ord F ∧
      ∀ e ∈ F, ∃ w ∈ e, ∃ u ∈ U, (SimpleGraph.fromEdgeSet F).Reachable u w := by
  rw [isStarForestOn_iff]
  refine and_congr_right fun hF ↦ ⟨fun hC e he ↦ ?_, fun hedge C ↦ ?_⟩
  · induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp (hF.subset_edgeSet he)
    have hadj : (SimpleGraph.fromEdgeSet F).Adj a b := ⟨he, hab.ne⟩
    let C := (SimpleGraph.fromEdgeSet F).connectedComponentMk a
    have haC : a ∈ C.supp := rfl
    have hbC : b ∈ C.supp := ConnectedComponent.eq.mpr hadj.symm.reachable
    rcases hC C with hsub | ⟨u, huC, huU⟩
    · exact (hab.ne (hsub haC hbC)).elim
    · exact ⟨a, Sym2.mem_mk_left a b, u, huU, ConnectedComponent.exact huC⟩
  · by_cases hsub : C.supp.Subsingleton
    · exact Or.inl hsub
    · obtain ⟨x, hxC, y, hyC, hxy⟩ := Set.not_subsingleton_iff.mp hsub
      obtain ⟨p⟩ := ConnectedComponent.exact (hxC.trans hyC.symm)
      cases p with
      | nil => exact (hxy rfl).elim
      | @cons _ z _ hadj _ =>
        obtain ⟨w, hw, u, huU, hruw⟩ := hedge _ hadj.1
        have hrwx : (SimpleGraph.fromEdgeSet F).Reachable w x := by
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact .refl _
          · exact hadj.symm.reachable
        exact Or.inr ⟨u, (ConnectedComponent.eq.mpr (hruw.trans hrwx)).trans hxC, huU⟩

lemma IsStarForestOn.reachable_forall_mem_of_mem {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStarForestOn G linV ord U F) {e : Sym2 V} (he : e ∈ F) :
    ∃ u ∈ U, ∀ z ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u z := by
  obtain ⟨w, hw, u, hu, hrw⟩ := (isStarForestOn_iff_forall_mem_reachable.mp h).2 e he
  refine ⟨u, hu, fun z hz ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
  have hadjF : (SimpleGraph.fromEdgeSet F).Adj a b :=
    ⟨he, (G.mem_edgeSet.mp (h.subset_edgeSet he)).ne⟩
  simp only [Sym2.mem_iff] at hw hz
  rcases hw with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | exact hrw | exact hrw.trans hadjF.reachable | exact hrw.trans hadjF.symm.reachable

/-- Every $\star$-tree `T` at `v` is a rooted tree at `v` in `G`. -/
theorem IsStarTreeAt.isRootedTreeAt {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {v : V} {T : Set (Sym2 V)}
    (h : IsStarTreeAt G linV ord v T) : IsRootedTreeAt G v T := by
  rw [isRootedTreeAt_iff]
  refine ⟨h.subset_edgeSet, h.isAcyclic, fun e he ↦ ?_⟩
  obtain ⟨w, hw, u, hu, hr⟩ := (isStarForestOn_iff_forall_mem_reachable.mp h).2 e he
  exact ⟨w, hw, (Set.mem_singleton_iff.mp hu) ▸ hr⟩

private lemma walk_reachable_mem_supp {H : SimpleGraph V} {a b z : V} (p : H.Walk a b)
    (hz : z ∈ p.support) : H.Reachable a z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; rfl
  | cons hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ Reachable.refl _) fun h ↦ hadj.reachable.trans (ih h)

/-- On a finite vertex type, any rooted $\star$-forest `F` on `U` satisfies
`(rootedForestVerts U F).ncard ≤ F.ncard + U.ncard` (allowing components of `F` to merge multiple
elements of `U`). -/
theorem IsStarForestOn.ncard_rootedForestVerts_le [Finite V] {G : SimpleGraph V}
    {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStarForestOn G linV ord U F) :
    (rootedForestVerts U F).ncard ≤ F.ncard + U.ncard := by
  cases nonempty_fintype V; classical
  let S := rootedForestVerts U F
  let H_S := (SimpleGraph.fromEdgeSet F).induce S
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype H_S.ConnectedComponent := Fintype.ofFinite _
  have hsum := (h.isAcyclic.induce S).ncard_edgeSet_add_card_connectedComponent
  have hedge_img : Sym2.map Subtype.val '' H_S.edgeSet = F := by
    apply Set.Subset.antisymm
    · rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ a b =>
      exact (H_S.mem_edgeSet.mp he).1
    · intro e he; induction e using Sym2.ind with | _ a b =>
      obtain ⟨u, hu, hall⟩ := h.reachable_forall_mem_of_mem he
      exact ⟨s(⟨a, u, hu, hall a (Sym2.mem_mk_left a b)⟩,
          ⟨b, u, hu, hall b (Sym2.mem_mk_right a b)⟩),
        H_S.mem_edgeSet.mpr ⟨he, (G.mem_edgeSet.mp (h.subset_edgeSet he)).ne⟩, rfl⟩
  have hedge : H_S.edgeSet.ncard = F.ncard := by
    rw [← hedge_img, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  let proj : U → H_S.ConnectedComponent :=
    fun u ↦ H_S.connectedComponentMk ⟨u.1, subset_rootedForestVerts U F u.2⟩
  have hsurj : Function.Surjective proj := fun c ↦ by
    obtain ⟨x, rfl⟩ := c.exists_rep
    obtain ⟨u, hu, ⟨p⟩⟩ := x.2
    refine ⟨⟨u, hu⟩, ConnectedComponent.sound ⟨p.induce S fun z hz ↦ ?_⟩⟩
    exact ⟨u, hu, walk_reachable_mem_supp p hz⟩
  have hcomp : Nat.card H_S.ConnectedComponent ≤ U.ncard := by
    rw [Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq U, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective proj hsurj
  rw [Nat.card_coe_set_eq] at hsum
  dsimp only [H_S, S] at hsum hedge hcomp ⊢
  omega

end PredicatesAndCardinality

/-! ### 2. Combinatorial Characterizations of `IsStarTreeAt` and Disjoint Two-Root Splitting -/

section Characterizations

variable {V : Type*}

private lemma exists_uniqueSourceAO_subsingleton {W : Type*} [Subsingleton W]
    (H : SimpleGraph W) (u : W) : ∃ ρ : H.AcyclicOrientation, ρ.HasUniqueSource u := by
  have hH : H = ⊥ := Subsingleton.elim _ _
  exact ⟨⟨⊥, hH ▸ Digraph.isOrientationOf_bot_iff.mpr rfl, Digraph.isAcyclic_bot⟩,
    AcyclicOrientation.hasUniqueSource_iff.mpr fun w ↦
      ⟨fun _ ↦ Subsingleton.elim w u, fun _ ↦ Digraph.isSource_bot w⟩⟩

private lemma subsingleton_component_ao {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {E : Set (Sym2 V)}
    (C : (SimpleGraph.fromEdgeSet E).ConnectedComponent)
    (hno : ∀ a b : C.supp, s(a.1, b.1) ∉ E) :
    ∃ (s₀ : C.supp) (ρ : (G.induce C.supp).AcyclicOrientation),
      (∀ x ∈ C.supp, linV.le s₀.1 x) ∧ ρ.HasUniqueSource s₀ ∧
      aoToStableTree
          (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ C.supp))) ρ s₀ =
        {e : Sym2 C.supp | Sym2.map Subtype.val e ∈ E} := by
  obtain ⟨w, hw⟩ := C.nonempty_supp
  have hwalk_eq : ∀ {x y : V}, (SimpleGraph.fromEdgeSet E).Walk x y →
      x ∈ C.supp → y ∈ C.supp → x = y := by
    intro x y p hx hy; induction p with
    | nil => rfl
    | @cons u z _ hadj _ _ =>
      have hz : z ∈ C.supp := (ConnectedComponent.eq.mpr hadj.symm.reachable).trans hx
      exact (hno ⟨u, hx⟩ ⟨z, hz⟩ hadj.1).elim
  let _ : Subsingleton C.supp := ⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨p⟩ := ConnectedComponent.exact (a.2.trans b.2.symm)
    exact hwalk_eq p a.2 b.2⟩
  let s₀ : C.supp := ⟨w, hw⟩
  obtain ⟨ρ₀, hρ₀⟩ := exists_uniqueSourceAO_subsingleton _ s₀
  refine ⟨s₀, ρ₀, fun x hx ↦ ?_, hρ₀, ?_⟩
  · have hxw : (⟨x, hx⟩ : C.supp) = s₀ := Subsingleton.elim _ _
    exact (congrArg Subtype.val hxw).symm ▸ @le_refl V linV.toPreorder x
  · rw [aoToStableTree_of_subsingleton]
    ext e; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
    induction e using Sym2.ind with | _ a b => exact hno a b

private def localSetEqIso (G : SimpleGraph V) {A B : Set V} (h : A = B) :
    G.induce A ≃g G.induce B where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, h.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma transport_ao_setEq {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {A B : Set V} (hAB : A = B) {E₁ E₂ : Set (Sym2 V)}
    (hE : ∀ a b : B, s(a.1, b.1) ∈ E₁ ↔ s(a.1, b.1) ∈ E₂)
    (s₀ : A) (ρ₀ : (G.induce A).AcyclicOrientation) (hρ₀ : ρ₀.HasUniqueSource s₀)
    (hao₀ : aoToStableTree
        (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ A))) ρ₀ s₀ =
      {e : Sym2 A | Sym2.map Subtype.val e ∈ E₁}) :
    let ψ := localSetEqIso G hAB
    (mapAO ψ ρ₀).HasUniqueSource (ψ s₀) ∧
      aoToStableTree
          (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ B)))
          (mapAO ψ ρ₀) (ψ s₀) =
        {e : Sym2 B | Sym2.map Subtype.val e ∈ E₂} := by
  intro ψ
  refine ⟨mapAO_hasUniqueSource ψ hρ₀, ?_⟩
  rw [aoToStableTree_mapAO ψ
    (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ A)))
    (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ B)))
    (fun e₁ e₂ ↦ by
      rw [comapEdgeLinearOrder_le_iff, comapEdgeLinearOrder_le_iff]
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d => rfl) ρ₀ s₀, hao₀]
  ext e; constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ a b =>
    exact (hE (ψ a) (ψ b)).mp he'
  · intro he
    induction e using Sym2.ind with | _ a b =>
    have he₁ : s((ψ.symm a).1, (ψ.symm b).1) ∈ E₁ := (hE a b).mpr he
    exact ⟨s(ψ.symm a, ψ.symm b), he₁, by simp [ψ.apply_symm_apply]⟩

private lemma walk_length_induce {H : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : H.Walk a b) (h : ∀ z ∈ p.support, z ∈ S), (p.induce S h).length = p.length
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ q, h =>
      congrArg (· + 1) (walk_length_induce q fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

private def fromEdgeSetPreimageIso (T : Set (Sym2 V)) (S : Set V) :
    SimpleGraph.fromEdgeSet {e : Sym2 S | Sym2.map Subtype.val e ∈ T} ≃g
      (SimpleGraph.fromEdgeSet T).induce S where
  toEquiv := Equiv.refl S
  map_rel_iff' {a b} := by
    simp only [Equiv.refl_apply, fromEdgeSet_adj, induce_adj, Subtype.coe_ne_coe]
    rfl

private lemma induce_rootedTreeVerts_reachable_and_dist {v : V} {T : Set (Sym2 V)}
    (x y : rootedTreeVerts v T) :
    (((SimpleGraph.fromEdgeSet T).induce (rootedTreeVerts v T)).Reachable x y ↔
      (SimpleGraph.fromEdgeSet T).Reachable x.1 y.1) ∧
    ((SimpleGraph.fromEdgeSet T).induce (rootedTreeVerts v T)).dist x y =
      (SimpleGraph.fromEdgeSet T).dist x.1 y.1 := by
  let S := rootedTreeVerts v T
  have hr : ((SimpleGraph.fromEdgeSet T).induce S).Reachable x y ↔
      (SimpleGraph.fromEdgeSet T).Reachable x.1 y.1 :=
    ⟨fun ⟨p⟩ ↦ ⟨p.map (Embedding.induce S).toHom⟩,
      fun ⟨p⟩ ↦ ⟨p.induce S fun z hz ↦ x.2.trans (walk_reachable_mem_supp p hz)⟩⟩
  refine ⟨hr, ?_⟩
  by_cases hxy : (SimpleGraph.fromEdgeSet T).Reachable x.1 y.1
  · have hxy' := hr.mpr hxy
    apply le_antisymm
    · obtain ⟨p, _, hp⟩ := hxy.exists_path_of_dist
      exact (dist_le (p.induce S fun z hz ↦ x.2.trans (walk_reachable_mem_supp p hz))).trans_eq
        ((walk_length_induce p _).trans hp)
    · obtain ⟨q, _, hq⟩ := hxy'.exists_path_of_dist
      exact (dist_le (q.map (Embedding.induce S).toHom)).trans_eq ((q.length_map _).trans hq)
  · have hxy' : ¬ ((SimpleGraph.fromEdgeSet T).induce S).Reachable x y := fun hc ↦ hxy (hr.mp hc)
    rw [dist_eq_zero_of_not_reachable hxy', dist_eq_zero_of_not_reachable hxy]

/-- Combinatorial characterization of `IsStarTreeAt G linV ord v T` when `v` is `linV`-minimal
among the vertices of `rootedTreeVerts v T`: `T` is a $\star$-tree at `v` iff `T` is a stable
rooted tree at `v` in `G` and every parent edge of `T` is `ord`-minimal among edges of `G` from the
same distance layer in `rootedTreeVerts v T` into the child vertex. -/
theorem isStarTreeAt_iff_of_le [Finite V] {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {v : V} {T : Set (Sym2 V)}
    (hv : ∀ x ∈ rootedTreeVerts v T, linV.le v x) :
    IsStarTreeAt G linV ord v T ↔
      IsStableRootedTreeAt G v T ∧
        ∀ ⦃x x' y : V⦄, (SimpleGraph.fromEdgeSet T).Adj x y →
          (SimpleGraph.fromEdgeSet T).dist v x + 1 = (SimpleGraph.fromEdgeSet T).dist v y →
          G.Adj x' y →
          x' ∈ rootedTreeVerts v T →
          (SimpleGraph.fromEdgeSet T).dist v x' = (SimpleGraph.fromEdgeSet T).dist v x →
          ord.le s(x, y) s(x', y) := by
  let S := rootedTreeVerts v T
  let v₀ : S := ⟨v, self_mem_rootedTreeVerts v T⟩
  let T_S : Set (Sym2 S) := {e : Sym2 S | Sym2.map Subtype.val e ∈ T}
  let ord_S := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ S))
  let φ_T := fromEdgeSetPreimageIso T S
  have hreach_S : ∀ a b : S, (SimpleGraph.fromEdgeSet T_S).Reachable a b ↔
      (SimpleGraph.fromEdgeSet T).Reachable a.1 b.1 := fun a b ↦
    φ_T.reachable_iff.symm.trans (induce_rootedTreeVerts_reachable_and_dist a b).1
  have hdist_S : ∀ a : S, (SimpleGraph.fromEdgeSet T_S).dist v₀ a =
      (SimpleGraph.fromEdgeSet T).dist v a.1 := fun a ↦
    (φ_T.dist_eq v₀ a).symm.trans (induce_rootedTreeVerts_reachable_and_dist v₀ a).2
  have hspan_S : rootedTreeVerts v₀ T_S = Set.univ :=
    Set.eq_univ_of_forall fun a ↦ (hreach_S v₀ a).mpr a.2
  refine ⟨fun hstar ↦ ?_, fun ⟨hst, hmin⟩ ↦ ?_⟩
  · have hrt : IsRootedTreeAt G v T := hstar.isRootedTreeAt
    let C_v := (SimpleGraph.fromEdgeSet T).connectedComponentMk v
    have hsupp : C_v.supp = S := by
      ext z; change (SimpleGraph.fromEdgeSet T).connectedComponentMk z =
        (SimpleGraph.fromEdgeSet T).connectedComponentMk v ↔ _
      rw [ConnectedComponent.eq]; exact reachable_comm
    obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := (isStarForest_iff.mp hstar.1).2.2 C_v
    obtain ⟨hρ_src, hao_S⟩ :=
      transport_ao_setEq hsupp (fun _ _ ↦ Iff.rfl) s₀ ρ₀ hρ₀ hao₀
    have hv_C : v ∈ C_v.supp := rfl
    have hs₀_S : s₀.1 ∈ S := hsupp ▸ s₀.2
    have hψs₀ : localSetEqIso G hsupp s₀ = v₀ :=
      Subtype.ext (@le_antisymm V linV.toPartialOrder _ _ (hs₀_le v hv_C) (hv s₀.1 hs₀_S))
    rw [hψs₀] at hρ_src hao_S
    obtain ⟨hst_S, -, hmin_S⟩ :=
      (mem_range_aoToStableTree_iff (G.induce S) ord_S v₀ T_S).mp
        ⟨mapAO (localSetEqIso G hsupp) ρ₀, hρ_src, hao_S⟩
    have hst : IsStableRootedTreeAt G v T := by
      rw [isStableRootedTreeAt_iff]
      refine ⟨hrt, fun k x hx y hy hxy hadj ↦ ?_⟩
      let xS : S := ⟨x, hx.1⟩; let yS : S := ⟨y, hy.1⟩
      exact hst_S.2 v₀ (Set.mem_singleton v₀) k
        ⟨(hreach_S v₀ xS).mpr hx.1, (hdist_S xS).trans hx.2⟩
        ⟨(hreach_S v₀ yS).mpr hy.1, (hdist_S yS).trans hy.2⟩
        (Subtype.coe_ne_coe.mp hxy) hadj
    refine ⟨hst, fun x x' y hadjT hdxy hadjG hx'S hdx' ↦ ?_⟩
    have hxS : x ∈ S := hrt.reachable_of_mem_edge hadjT.1 (Sym2.mem_mk_left x y)
    have hyS : y ∈ S := hrt.reachable_of_mem_edge hadjT.1 (Sym2.mem_mk_right x y)
    let a : S := ⟨x, hxS⟩; let a' : S := ⟨x', hx'S⟩; let b : S := ⟨y, hyS⟩
    have hadjTS : (SimpleGraph.fromEdgeSet T_S).Adj a b := ⟨hadjT.1, Subtype.coe_ne_coe.mp hadjT.2⟩
    have hadjGS : (G.induce S).Adj a' b := hadjG
    exact hmin_S hadjTS (by rw [hdist_S a, hdist_S b]; exact hdxy) hadjGS
      (by rw [hdist_S a', hdist_S a]; exact hdx')
  · have hrt : IsRootedTreeAt G v T := hst.isRootedTreeAt
    have hrt_S : IsRootedTreeAt (G.induce S) v₀ T_S := by
      rw [isRootedTreeAt_iff]
      refine ⟨fun e he ↦ ?_, φ_T.isAcyclic_iff.mpr (hrt.isAcyclic.induce S), fun e he ↦ ?_⟩
      · induction e using Sym2.ind with | _ a b =>
        exact (G.induce S).mem_edgeSet.mpr (G.mem_edgeSet.mp (hrt.subset_edgeSet he))
      · induction e using Sym2.ind with | _ a b =>
        exact ⟨a, Sym2.mem_mk_left a b, (hreach_S v₀ a).mpr a.2⟩
    have hst_S : IsStableRootedTreeAt (G.induce S) v₀ T_S := by
      rw [isStableRootedTreeAt_iff]
      refine ⟨hrt_S, fun k a ha b hb hab hadj ↦ ?_⟩
      exact hst.2 v (Set.mem_singleton v) k ⟨a.2, (hdist_S a).symm.trans ha.2⟩
        ⟨b.2, (hdist_S b).symm.trans hb.2⟩ (Subtype.coe_ne_coe.mpr hab) hadj
    obtain ⟨ρ, hρ, hao⟩ := (mem_range_aoToStableTree_iff (G.induce S) ord_S v₀ T_S).mpr
      ⟨hst_S, hspan_S, fun a a' b hadjTS hdab hadjG hda' ↦
        hmin ⟨hadjTS.1, Subtype.coe_ne_coe.mpr hadjTS.2⟩
          (by
            dsimp only [Function.Embedding.subtype_apply]
            rw [← hdist_S a, ← hdist_S b]; exact hdab)
          hadjG a'.2
          (by
            dsimp only [Function.Embedding.subtype_apply]
            rw [← hdist_S a', ← hdist_S a]; exact hda')⟩
    rw [isStarTreeAt_def, isStarForestOn_iff_forall_mem_reachable, isStarForest_iff]
    refine ⟨⟨hrt.subset_edgeSet, hrt.isAcyclic, fun C ↦ ?_⟩, fun e he ↦ ?_⟩
    · by_cases hCv : C = (SimpleGraph.fromEdgeSet T).connectedComponentMk v
      · have hsupp : S = C.supp := by
          ext z; rw [hCv]
          change _ ↔ (SimpleGraph.fromEdgeSet T).connectedComponentMk z =
            (SimpleGraph.fromEdgeSet T).connectedComponentMk v
          rw [ConnectedComponent.eq]; exact reachable_comm
        obtain ⟨hρ_C, hao_C⟩ := transport_ao_setEq hsupp (fun _ _ ↦ Iff.rfl) v₀ ρ hρ hao
        exact ⟨localSetEqIso G hsupp v₀, mapAO (localSetEqIso G hsupp) ρ,
          fun x hx ↦ hv x (show x ∈ S from hsupp.symm ▸ hx), hρ_C, hao_C⟩
      · exact subsingleton_component_ao C fun a b hab ↦
          hCv (a.2.symm.trans (ConnectedComponent.eq.mpr
            (hrt.reachable_of_mem_edge hab (Sym2.mem_mk_left a.1 b.1)).symm))
    · obtain ⟨w, hw, hr⟩ := (isRootedTreeAt_iff.mp hrt).2.2 e he
      exact ⟨w, hw, v, Set.mem_singleton v, hr⟩

/-- Disjoint two-root splitting for `IsStarForestOn G linV ord {u₁, u₂} F`: when `u₁` and `u₂` are
not mutually reachable in `SimpleGraph.fromEdgeSet F`, `F` is a rooted $\star$-forest on `{u₁, u₂}`
iff `F` is a rooted forest on `{u₁, u₂}` whose `u₁`- and `u₂`-components are $\star$-trees at `u₁`
and `u₂`. -/
theorem isStarForestOn_pair_iff_of_not_reachable {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {u₁ u₂ : V} (hne : u₁ ≠ u₂)
    {F : Set (Sym2 V)} (hnr : ¬ (SimpleGraph.fromEdgeSet F).Reachable u₁ u₂) :
    IsStarForestOn G linV ord {u₁, u₂} F ↔
      IsRootedForestOn G {u₁, u₂} F ∧
        IsStarTreeAt G linV ord u₁ {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u₁ w} ∧
        IsStarTreeAt G linV ord u₂
          {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u₂ w} := by
  let F₁ := {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u₁ w}
  let F₂ := {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u₂ w}
  have hpair : ({u₁, u₂} : Set V).Pairwise
      fun a b ↦ ¬ (SimpleGraph.fromEdgeSet F).Reachable a b := by
    intro a ha b hb hab hr
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hnr hr
    · exact hnr hr.symm
    · exact hab rfl
  have hr_comp : ∀ {u : V}, IsRootedForestOn G {u₁, u₂} F → ∀ x : V,
      (SimpleGraph.fromEdgeSet
        {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w}).Reachable
        u x ↔ (SimpleGraph.fromEdgeSet F).Reachable u x := fun {u} hrf x ↦ by
    have hsub_u : {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w} ⊆ F :=
      fun _ h ↦ h.1
    refine ⟨fun hr ↦ hr.mono (fromEdgeSet_mono hsub_u), fun ⟨p⟩ ↦ ⟨p.transfer _ ?_⟩⟩
    intro e he
    have heF : e ∈ F := hrf.edgeSet_fromEdgeSet ▸ p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨⟨heF, ?_⟩, G.edgeSet_subset_compl_diagSet (hrf.subset_edgeSet heF)⟩
    induction e using Sym2.ind with | _ a b =>
    exact ⟨a, Sym2.mem_mk_left a b,
      walk_reachable_mem_supp p (p.fst_mem_support_of_mem_edges he)⟩
  have hpre_eq : ∀ {u : V} (hrf : IsRootedForestOn G {u₁, u₂} F),
      let Cu := (SimpleGraph.fromEdgeSet F).connectedComponentMk u
      let Cu' := (SimpleGraph.fromEdgeSet
        {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w}).connectedComponentMk u
      Cu'.supp = Cu.supp ∧ ∀ a b : Cu.supp,
        s(a.1, b.1) ∈ F ↔
          s(a.1, b.1) ∈ {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w} := by
    intro u hrf Cu Cu'
    refine ⟨?_, fun a b ↦ ⟨fun he ↦ ⟨he, a.1, Sym2.mem_mk_left a.1 b.1,
      ConnectedComponent.exact a.2.symm⟩, fun he ↦ he.1⟩⟩
    ext z
    simp only [ConnectedComponent.mem_supp_iff, Cu', Cu, ConnectedComponent.eq]
    exact ⟨fun h ↦ ((hr_comp hrf z).mp h.symm).symm,
      fun h ↦ ((hr_comp hrf z).mpr h.symm).symm⟩
  refine ⟨fun hstar ↦ ?_, fun ⟨hrf, h1, h2⟩ ↦ ?_⟩
  · have hrf : IsRootedForestOn G {u₁, u₂} F :=
      ⟨hstar.subset_edgeSet, hstar.isAcyclic,
        (isStarForestOn_iff_forall_mem_reachable.mp hstar).2, hpair⟩
    have htree : ∀ u ∈ ({u₁, u₂} : Set V),
        IsStarTreeAt G linV ord u
          {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w} := fun u _ ↦ by
      let Fu := {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w}
      have hFu_sub : Fu ⊆ F := fun _ h ↦ h.1
      rw [isStarTreeAt_def, isStarForestOn_iff_forall_mem_reachable, isStarForest_iff]
      refine ⟨⟨hFu_sub.trans hrf.subset_edgeSet,
        hrf.isAcyclic.anti (fromEdgeSet_mono hFu_sub), fun C' ↦ ?_⟩, fun e he ↦ ?_⟩
      · by_cases hCu' : C' = (SimpleGraph.fromEdgeSet Fu).connectedComponentMk u
        · subst hCu'
          let Cu := (SimpleGraph.fromEdgeSet F).connectedComponentMk u
          obtain ⟨hsupp_eq, hedge_iff⟩ := hpre_eq (u := u) hrf
          obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := (isStarForest_iff.mp hstar.1).2.2 Cu
          obtain ⟨hρ_C', hao_C'⟩ := transport_ao_setEq hsupp_eq.symm
            (fun a b ↦ hedge_iff ⟨a.1, hsupp_eq ▸ a.2⟩ ⟨b.1, hsupp_eq ▸ b.2⟩)
            s₀ ρ₀ hρ₀ hao₀
          exact ⟨localSetEqIso G hsupp_eq.symm s₀, mapAO (localSetEqIso G hsupp_eq.symm) ρ₀,
            fun x hx ↦ hs₀_le x (hsupp_eq ▸ hx), hρ_C', hao_C'⟩
        · exact subsingleton_component_ao C' fun a b hab ↦ by
            obtain ⟨z, hz, hru⟩ := hab.2
            have hr_uz : (SimpleGraph.fromEdgeSet Fu).Reachable u z := (hr_comp hrf z).mpr hru
            have hne' := (G.mem_edgeSet.mp (hrf.subset_edgeSet hab.1)).ne
            have hadj_ab : (SimpleGraph.fromEdgeSet Fu).Adj a.1 b.1 := ⟨hab, hne'⟩
            have hr_ua : (SimpleGraph.fromEdgeSet Fu).Reachable u a.1 := by
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact hr_uz
              · exact hr_uz.trans hadj_ab.symm.reachable
            exact hCu' (a.2.symm.trans (ConnectedComponent.eq.mpr hr_ua.symm))
      · obtain ⟨w, hw, hr⟩ := he.2
        exact ⟨w, hw, u, Set.mem_singleton u, (hr_comp hrf w).mpr hr⟩
    exact ⟨hrf, htree u₁ (Or.inl rfl), htree u₂ (Or.inr rfl)⟩
  · rw [isStarForestOn_iff_forall_mem_reachable, isStarForest_iff]
    refine ⟨⟨hrf.subset_edgeSet, hrf.isAcyclic, fun C ↦ ?_⟩, hrf.2.2.1⟩
    by_cases hC1 : C = (SimpleGraph.fromEdgeSet F).connectedComponentMk u₁
    · subst hC1
      obtain ⟨hsupp_eq, hedge_iff⟩ := hpre_eq (u := u₁) hrf
      let C₁' := (SimpleGraph.fromEdgeSet F₁).connectedComponentMk u₁
      obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := (isStarForest_iff.mp h1.1).2.2 C₁'
      obtain ⟨hρ_C, hao_C⟩ := transport_ao_setEq hsupp_eq
        (fun a b ↦ (hedge_iff a b).symm) s₀ ρ₀ hρ₀ hao₀
      exact ⟨localSetEqIso G hsupp_eq s₀, mapAO (localSetEqIso G hsupp_eq) ρ₀,
        fun x hx ↦ hs₀_le x (hsupp_eq.symm ▸ hx), hρ_C, hao_C⟩
    · by_cases hC2 : C = (SimpleGraph.fromEdgeSet F).connectedComponentMk u₂
      · subst hC2
        obtain ⟨hsupp_eq, hedge_iff⟩ := hpre_eq (u := u₂) hrf
        let C₂' := (SimpleGraph.fromEdgeSet F₂).connectedComponentMk u₂
        obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := (isStarForest_iff.mp h2.1).2.2 C₂'
        obtain ⟨hρ_C, hao_C⟩ := transport_ao_setEq hsupp_eq
          (fun a b ↦ (hedge_iff a b).symm) s₀ ρ₀ hρ₀ hao₀
        exact ⟨localSetEqIso G hsupp_eq s₀, mapAO (localSetEqIso G hsupp_eq) ρ₀,
          fun x hx ↦ hs₀_le x (hsupp_eq.symm ▸ hx), hρ_C, hao_C⟩
      · exact subsingleton_component_ao C fun a b hab ↦ by
          obtain ⟨u, hu, hall⟩ := hrf.reachable_forall_mem_of_mem hab
          have hCu : C = (SimpleGraph.fromEdgeSet F).connectedComponentMk u :=
            a.2.symm.trans (ConnectedComponent.eq.mpr (hall a.1 (Sym2.mem_mk_left a.1 b.1)).symm)
          rcases hu with rfl | rfl
          · exact hC1 hCu
          · exact hC2 hCu

end Characterizations

/-! ### 3. Fundamental Rooted Star-Forest Recurrences (Eqs. 5.1 and 5.2) -/

section FundamentalRecurrences

variable {V : Type*}

private lemma walk_stay_in_set {E₁ E₂ : Set (Sym2 V)} {S : Set V}
    (h₁ : ∀ e ∈ E₁, ∀ z ∈ e, z ∈ S) (h₂ : ∀ e ∈ E₂, ∀ z ∈ e, z ∉ S)
    {a b : V} (p : (SimpleGraph.fromEdgeSet (E₁ ∪ E₂)).Walk a b) : a ∈ S ↔ b ∈ S := by
  induction p with
  | nil => exact Iff.rfl
  | @cons u w z hadj r ih =>
    have hstep : u ∈ S ↔ w ∈ S := by
      rcases hadj.1 with he₁ | he₂
      · exact iff_of_true (h₁ _ he₁ u (Sym2.mem_mk_left u w))
          (h₁ _ he₁ w (Sym2.mem_mk_right u w))
      · exact iff_of_false (h₂ _ he₂ u (Sym2.mem_mk_left u w))
          (h₂ _ he₂ w (Sym2.mem_mk_right u w))
    exact hstep.trans ih

private lemma reachable_union_compl_left_iff {F₁ : Set (Sym2 V)} {S : Set V}
    (h₁ : ∀ e ∈ F₁, ∀ z ∈ e, z ∈ S) (F₂ : Set (Sym2 (Sᶜ : Set V)))
    {a : V} (ha : a ∈ S) (b : V) :
    (SimpleGraph.fromEdgeSet (F₁ ∪ Sym2.map Subtype.val '' F₂)).Reachable a b ↔
      (SimpleGraph.fromEdgeSet F₁).Reachable a b := by
  classical
  have h₂ : ∀ e ∈ Sym2.map Subtype.val '' F₂, ∀ z ∈ e, z ∉ S := by
    rintro _ ⟨e', -, rfl⟩ z hz; induction e' using Sym2.ind with | _ x y =>
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact x.2
    · exact y.2
  refine ⟨fun ⟨p⟩ ↦ ⟨p.transfer _ fun e he ↦ ?_⟩,
    fun hr ↦ hr.mono (fromEdgeSet_mono Set.subset_union_left)⟩
  have hed := p.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_fromEdgeSet] at hed ⊢
  refine ⟨hed.1.resolve_right fun he₂ ↦ ?_, hed.2⟩
  induction e using Sym2.ind with | _ x y =>
  have hxS : x ∈ S := (walk_stay_in_set h₁ h₂
    (p.takeUntil x (p.fst_mem_support_of_mem_edges he))).mp ha
  exact h₂ _ he₂ x (Sym2.mem_mk_left x y) hxS

private lemma reachable_union_compl_right_iff {F₁ : Set (Sym2 V)} {S : Set V}
    (h₁ : ∀ e ∈ F₁, ∀ z ∈ e, z ∈ S) (F₂ : Set (Sym2 (Sᶜ : Set V)))
    (a b : (Sᶜ : Set V)) :
    (SimpleGraph.fromEdgeSet (F₁ ∪ Sym2.map Subtype.val '' F₂)).Reachable a.1 b.1 ↔
      (SimpleGraph.fromEdgeSet F₂).Reachable a b := by
  have h₂ : ∀ e ∈ Sym2.map Subtype.val '' F₂, ∀ z ∈ e, z ∉ S := by
    rintro _ ⟨e', -, rfl⟩ z hz; induction e' using Sym2.ind with | _ x y =>
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact x.2
    · exact y.2
  let hom₂ : SimpleGraph.fromEdgeSet F₂ →g
      SimpleGraph.fromEdgeSet (F₁ ∪ Sym2.map Subtype.val '' F₂) :=
    ⟨Subtype.val, fun {x y} hxy ↦
      ⟨Or.inr ⟨s(x, y), hxy.1, rfl⟩, Subtype.coe_ne_coe.mpr hxy.2⟩⟩
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨q⟩ ↦ ⟨q.map hom₂⟩⟩
  have hwalk : ∀ {x y : V}
      (r : (SimpleGraph.fromEdgeSet (F₁ ∪ Sym2.map Subtype.val '' F₂)).Walk x y)
      (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ), (SimpleGraph.fromEdgeSet F₂).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y r hx hy; induction r with
    | nil => exact .refl _
    | @cons u w z hadj r' ih =>
      have hw : w ∈ Sᶜ := fun hwS ↦ hx ((walk_stay_in_set h₁ h₂ (Walk.cons hadj Walk.nil)).mpr hwS)
      have he₂ : s(u, w) ∈ Sym2.map Subtype.val '' F₂ :=
        hadj.1.resolve_left fun he₁ ↦ hx (h₁ _ he₁ u (Sym2.mem_mk_left u w))
      obtain ⟨e', he'F₂, hmap⟩ := he₂
      have he'_eq : s(⟨u, hx⟩, ⟨w, hw⟩) = e' :=
        Sym2.map.injective Subtype.val_injective hmap.symm
      have hadj₂ : (SimpleGraph.fromEdgeSet F₂).Adj ⟨u, hx⟩ ⟨w, hw⟩ :=
        ⟨show s(⟨u, hx⟩, ⟨w, hw⟩) ∈ F₂ from he'_eq.symm ▸ he'F₂, Subtype.coe_ne_coe.mp hadj.2⟩
      exact hadj₂.reachable.trans (ih hw hy)
  exact hwalk p a.2 b.2

private def induceComplSubIso (G : SimpleGraph V) {S C : Set V} {D : Set (Sᶜ : Set V)}
    (hCD : ∀ z : V, z ∈ C ↔ ∃ hz : z ∈ (Sᶜ : Set V), (⟨z, hz⟩ : (Sᶜ : Set V)) ∈ D) :
    G.induce C ≃g (G.induce Sᶜ).induce D where
  toEquiv :=
    { toFun := fun x ↦ ⟨⟨x.1, (hCD x.1).mp x.2 |>.1⟩, (hCD x.1).mp x.2 |>.2⟩
      invFun := fun y ↦ ⟨y.1.1, (hCD y.1.1).mpr ⟨y.1.2, y.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private noncomputable def splitStarForestOnEquiv (G : SimpleGraph V) (linV : LinearOrder V)
    (ord : LinearOrder (Sym2 V)) (U : Set V) :
    (Σ F : {F : Set (Sym2 V) // IsStarForestOn G linV ord U F},
      {F' : Set (Sym2 ((rootedForestVerts U F.1)ᶜ : Set V)) //
        IsStarForest (G.induce (rootedForestVerts U F.1)ᶜ)
          (comapVertexLinearOrder linV (Function.Embedding.subtype _))
          (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) F'}) ≃
      {H : Set (Sym2 V) // IsStarForest G linV ord H} := by
  classical
  let compU (H : Set (Sym2 V)) : Set (Sym2 V) :=
    {e ∈ H | ∃ w ∈ e, ∃ u ∈ U, (SimpleGraph.fromEdgeSet H).Reachable u w}
  let remU (H : Set (Sym2 V)) : Set (Sym2 ((rootedForestVerts U (compU H))ᶜ : Set V)) :=
    {e | Sym2.map Subtype.val e ∈ H}
  have hcompU_verts : ∀ {H : Set (Sym2 V)}, H ⊆ G.edgeSet →
      ∀ e ∈ compU H, ∀ z ∈ e, z ∈ rootedForestVerts U (compU H) := by
    intro H hHsub e he z hz
    have htr : ∀ {a b : V} (p : (SimpleGraph.fromEdgeSet H).Walk a b), a ∈ U →
        (SimpleGraph.fromEdgeSet (compU H)).Reachable a b := fun {a b} p ha ↦
      ⟨p.transfer _ fun f hf ↦ by
        have hed := p.edges_subset_edgeSet hf
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hed ⊢
        refine ⟨⟨hed.1, ?_⟩, hed.2⟩
        induction f using Sym2.ind with | _ x y =>
        exact ⟨x, Sym2.mem_mk_left x y, a, ha,
          walk_reachable_mem_supp p (p.fst_mem_support_of_mem_edges hf)⟩⟩
    obtain ⟨w, hw, u, hu, ⟨p⟩⟩ := he.2
    have hruw : (SimpleGraph.fromEdgeSet (compU H)).Reachable u w := htr p hu
    induction e using Sym2.ind with | _ a b =>
    have hadj : (SimpleGraph.fromEdgeSet (compU H)).Adj a b :=
      ⟨he, (G.mem_edgeSet.mp (hHsub he.1)).ne⟩
    refine ⟨u, hu, ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
      first | exact hruw | exact hruw.trans hadj.reachable | exact hruw.trans hadj.symm.reachable
  have hunion_eq : ∀ {H : Set (Sym2 V)}, H ⊆ G.edgeSet →
      compU H ∪ Sym2.map Subtype.val '' remU H = H := fun {H} hHsub ↦ by
    have hsub_c : compU H ⊆ H := fun _ h ↦ h.1
    apply Set.Subset.antisymm
    · rintro e (he | ⟨e', he', rfl⟩)
      · exact he.1
      · exact he'
    · intro e he
      by_cases heC : e ∈ compU H
      · exact Or.inl heC
      · refine Or.inr ?_
        induction e using Sym2.ind with | _ a b =>
        have ha : a ∈ (rootedForestVerts U (compU H))ᶜ := fun ⟨u, hu, hr⟩ ↦
          heC ⟨he, a, Sym2.mem_mk_left a b, u, hu, hr.mono (fromEdgeSet_mono hsub_c)⟩
        have hb : b ∈ (rootedForestVerts U (compU H))ᶜ := fun ⟨u, hu, hr⟩ ↦
          heC ⟨he, b, Sym2.mem_mk_right a b, u, hu, hr.mono (fromEdgeSet_mono hsub_c)⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he, rfl⟩
  have hfwd : ∀ H : {H : Set (Sym2 V) // IsStarForest G linV ord H},
      IsStarForestOn G linV ord U (compU H.1) ∧
        IsStarForest (G.induce (rootedForestVerts U (compU H.1))ᶜ)
          (comapVertexLinearOrder linV (Function.Embedding.subtype _))
          (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) (remU H.1) := by
    rintro ⟨H, hH⟩
    let S := rootedForestVerts U (compU H)
    have hcomp_sub : compU H ⊆ H := fun _ h ↦ h.1
    have h₁ : ∀ e ∈ compU H, ∀ z ∈ e, z ∈ S := hcompU_verts hH.subset_edgeSet
    have hu_eq : compU H ∪ Sym2.map Subtype.val '' remU H = H := hunion_eq hH.subset_edgeSet
    have hF₁_star : IsStarForestOn G linV ord U (compU H) := by
      rw [isStarForestOn_iff_forall_mem_reachable, isStarForest_iff]
      refine ⟨⟨hcomp_sub.trans hH.subset_edgeSet,
        hH.isAcyclic.anti (fromEdgeSet_mono hcomp_sub), fun C ↦ ?_⟩, fun e he ↦ ?_⟩
      · by_cases hCS : ∃ x ∈ C.supp, x ∈ S
        · obtain ⟨x, hxC, hxS⟩ := hCS
          let CH := (SimpleGraph.fromEdgeSet H).connectedComponentMk x
          have hsupp : CH.supp = C.supp := by
            ext z; rw [← hxC]
            change (SimpleGraph.fromEdgeSet H).connectedComponentMk z = _ ↔
              (SimpleGraph.fromEdgeSet (compU H)).connectedComponentMk z = _
            rw [ConnectedComponent.eq, ConnectedComponent.eq,
              reachable_comm (G := SimpleGraph.fromEdgeSet H),
              reachable_comm (G := SimpleGraph.fromEdgeSet (compU H))]
            have hkey := reachable_union_compl_left_iff h₁ (remU H) hxS z
            rwa [hu_eq] at hkey
          obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := (isStarForest_iff.mp hH).2.2 CH
          have hedge_iff : ∀ a b : C.supp, s(a.1, b.1) ∈ H ↔ s(a.1, b.1) ∈ compU H := by
            intro a b; refine ⟨fun heH ↦ ⟨heH, ?_⟩, fun heC ↦ heC.1⟩
            have hrx : (SimpleGraph.fromEdgeSet (compU H)).Reachable x a.1 :=
              ConnectedComponent.exact (hxC.trans a.2.symm)
            obtain ⟨u, hu, hux⟩ := hxS
            exact ⟨a.1, Sym2.mem_mk_left a.1 b.1, u, hu,
              (hux.trans hrx).mono (fromEdgeSet_mono hcomp_sub)⟩
          obtain ⟨hρ_C, hao_C⟩ := transport_ao_setEq hsupp hedge_iff s₀ ρ₀ hρ₀ hao₀
          exact ⟨localSetEqIso G hsupp s₀, mapAO (localSetEqIso G hsupp) ρ₀,
            fun z hz ↦ hs₀_le z (hsupp.symm ▸ hz), hρ_C, hao_C⟩
        · push Not at hCS
          exact subsingleton_component_ao C fun a b hab ↦
            hCS a.1 a.2 (h₁ _ hab a.1 (Sym2.mem_mk_left a.1 b.1))
      · obtain ⟨u, hu, hr⟩ := h₁ e he _ (Sym2.out_fst_mem e)
        exact ⟨_, Sym2.out_fst_mem e, u, hu, hr⟩
    have hF₂_star : IsStarForest (G.induce Sᶜ)
        (comapVertexLinearOrder linV (Function.Embedding.subtype _))
        (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) (remU H) := by
      rw [isStarForest_iff]
      refine ⟨fun e he ↦ ?_, ?_, fun D ↦ ?_⟩
      · induction e using Sym2.ind with | _ a b =>
        exact (G.induce Sᶜ).mem_edgeSet.mpr (G.mem_edgeSet.mp (hH.subset_edgeSet he))
      · let homRem : SimpleGraph.fromEdgeSet (remU H) →g SimpleGraph.fromEdgeSet H :=
          ⟨Subtype.val, fun {a b} hab ↦ ⟨hab.1, Subtype.coe_ne_coe.mpr hab.2⟩⟩
        exact hH.isAcyclic.comap homRem Subtype.val_injective
      · obtain ⟨w, hwD⟩ := D.nonempty_supp
        let CH := (SimpleGraph.fromEdgeSet H).connectedComponentMk w.1
        have hCD : ∀ z : V, z ∈ CH.supp ↔
            ∃ hz : z ∈ (Sᶜ : Set V), (⟨z, hz⟩ : (Sᶜ : Set V)) ∈ D.supp := by
          intro z; constructor
          · intro hzCH
            have hrz : (SimpleGraph.fromEdgeSet H).Reachable z w.1 :=
              ConnectedComponent.exact hzCH
            have hrz_u :
                (SimpleGraph.fromEdgeSet
                  (compU H ∪ Sym2.map Subtype.val '' remU H)).Reachable z w.1 := by
              rwa [hu_eq]
            have hzSc : z ∈ (Sᶜ : Set V) := fun hzS ↦ w.2 <| by
              have hr' : (SimpleGraph.fromEdgeSet (compU H)).Reachable z w.1 :=
                (reachable_union_compl_left_iff h₁ (remU H) hzS w.1).mp hrz_u
              obtain ⟨u, hu, huz⟩ := hzS
              exact ⟨u, hu, huz.trans hr'⟩
            refine ⟨hzSc, ?_⟩
            rw [← hwD]; exact ConnectedComponent.eq.mpr
              ((reachable_union_compl_right_iff h₁ (remU H) ⟨z, hzSc⟩ w).mp hrz_u)
          · rintro ⟨hzSc, hzD⟩
            have hrz : (SimpleGraph.fromEdgeSet (remU H)).Reachable ⟨z, hzSc⟩ w :=
              ConnectedComponent.exact (hzD.trans hwD.symm)
            have hrz_u := (reachable_union_compl_right_iff h₁ (remU H) ⟨z, hzSc⟩ w).mpr hrz
            rw [hu_eq] at hrz_u
            exact ConnectedComponent.eq.mpr hrz_u
        obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := (isStarForest_iff.mp hH).2.2 CH
        let ψ := induceComplSubIso G hCD
        refine ⟨ψ s₀, mapAO ψ ρ₀, fun x hx ↦ hs₀_le x.1 ((hCD x.1).mpr ⟨x.2, hx⟩),
          mapAO_hasUniqueSource ψ hρ₀, ?_⟩
        rw [aoToStableTree_mapAO ψ
          (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ CH.supp)))
          (comapEdgeLinearOrder
            (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (Sᶜ : Set V))))
            (Function.Embedding.subtype (· ∈ D.supp)))
          (fun e₁ e₂ ↦ by
            rw [comapEdgeLinearOrder_le_iff, comapEdgeLinearOrder_le_iff,
              comapEdgeLinearOrder_le_iff]
            induction e₁ using Sym2.ind with | _ a b =>
            induction e₂ using Sym2.ind with | _ c d => rfl) ρ₀ s₀, hao₀]
        ext e; constructor
        · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
        · intro he; induction e using Sym2.ind with | _ a b =>
          exact ⟨s(ψ.symm a, ψ.symm b), he,
            congrArg₂ (fun x y ↦ s(x, y))
              (ψ.toEquiv.apply_symm_apply a) (ψ.toEquiv.apply_symm_apply b)⟩
    exact ⟨hF₁_star, hF₂_star⟩
  have hbwd : ∀ (F₁ : {F : Set (Sym2 V) // IsStarForestOn G linV ord U F})
      (F₂ : {F' : Set (Sym2 ((rootedForestVerts U F₁.1)ᶜ : Set V)) //
        IsStarForest (G.induce (rootedForestVerts U F₁.1)ᶜ)
          (comapVertexLinearOrder linV (Function.Embedding.subtype _))
          (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) F'}),
      IsStarForest G linV ord (F₁.1 ∪ Sym2.map Subtype.val '' F₂.1) ∧
        compU (F₁.1 ∪ Sym2.map Subtype.val '' F₂.1) = F₁.1 := by
    rintro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
    let S := rootedForestVerts U F₁
    let H := F₁ ∪ Sym2.map Subtype.val '' F₂
    have h₁ : ∀ e ∈ F₁, ∀ z ∈ e, z ∈ S := fun e he z hz ↦ by
      obtain ⟨u, hu, hall⟩ := hF₁.reachable_forall_mem_of_mem he
      exact ⟨u, hu, hall z hz⟩
    have h₂ : ∀ e ∈ Sym2.map Subtype.val '' F₂, ∀ z ∈ e, z ∉ S := by
      rintro _ ⟨e', -, rfl⟩ z hz; induction e' using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact x.2
      · exact y.2
    have hsub : H ⊆ G.edgeSet := by
      rintro e (he₁ | ⟨e', he₂, rfl⟩)
      · exact hF₁.subset_edgeSet he₁
      · induction e' using Sym2.ind with | _ a b =>
        exact G.mem_edgeSet.mpr ((G.induce Sᶜ).mem_edgeSet.mp (hF₂.subset_edgeSet he₂))
    have hacyc : (SimpleGraph.fromEdgeSet H).IsAcyclic := by
      intro x c hc
      by_cases hxS : x ∈ S
      · have hc₁ : (c.transfer (SimpleGraph.fromEdgeSet F₁) fun e he ↦ by
            have hed := c.edges_subset_edgeSet he
            rw [SimpleGraph.edgeSet_fromEdgeSet] at hed ⊢
            refine ⟨hed.1.resolve_right fun he₂ ↦ ?_, hed.2⟩
            induction e using Sym2.ind with | _ a b =>
            have haS : a ∈ S := (walk_stay_in_set h₁ h₂
              (c.takeUntil a (c.fst_mem_support_of_mem_edges he))).mp hxS
            exact h₂ _ he₂ a (Sym2.mem_mk_left a b) haS).IsCycle := hc.transfer _
        exact hF₁.isAcyclic _ hc₁
      · have hmem : ∀ z ∈ c.support, z ∈ (Sᶜ : Set V) := fun z hz hzS ↦
          hxS ((walk_stay_in_set h₁ h₂ (c.takeUntil z hz)).mpr hzS)
        let homLift : SimpleGraph.fromEdgeSet F₂ →g SimpleGraph.fromEdgeSet H :=
          ⟨Subtype.val, fun {u w} huw ↦
            ⟨Or.inr ⟨s(u, w), huw.1, rfl⟩, Subtype.coe_ne_coe.mpr huw.2⟩⟩
        have hlift : ∀ {a b : V} (p : (SimpleGraph.fromEdgeSet H).Walk a b)
            (ha : a ∈ (Sᶜ : Set V)) (hb : b ∈ (Sᶜ : Set V)),
            (∀ z ∈ p.support, z ∈ (Sᶜ : Set V)) →
            ∃ q : (SimpleGraph.fromEdgeSet F₂).Walk ⟨a, ha⟩ ⟨b, hb⟩,
              q.map homLift = p := by
          intro a b p ha hb hm; induction p with
          | nil => exact ⟨Walk.nil, rfl⟩
          | @cons u w z hadj r ih =>
            have hw : w ∈ (Sᶜ : Set V) := hm w (by simp)
            obtain ⟨q', hq'⟩ := ih hw hb fun t ht ↦ hm t (List.mem_cons_of_mem _ ht)
            have he₂ := hadj.1.resolve_left fun he₁ ↦ ha (h₁ _ he₁ u (Sym2.mem_mk_left u w))
            obtain ⟨e', he'F₂, hmap⟩ := he₂
            have he'_eq : s(⟨u, ha⟩, ⟨w, hw⟩) = e' :=
              Sym2.map.injective Subtype.val_injective hmap.symm
            have hadj₂ : (SimpleGraph.fromEdgeSet F₂).Adj ⟨u, ha⟩ ⟨w, hw⟩ :=
              ⟨show s(⟨u, ha⟩, ⟨w, hw⟩) ∈ F₂ from he'_eq.symm ▸ he'F₂,
                Subtype.coe_ne_coe.mp hadj.2⟩
            exact ⟨Walk.cons hadj₂ q', by rw [Walk.map_cons, hq']⟩
        obtain ⟨q, hq⟩ := hlift c hxS hxS hmem
        exact hF₂.isAcyclic q
          ((Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp (hq.symm ▸ hc))
    have hcomp_eq : compU H = F₁ := by
      apply Set.Subset.antisymm
      · rintro e ⟨heH, w, hw, u, hu, hruw⟩
        have huS : u ∈ S := subset_rootedForestVerts U F₁ hu
        have hwS : w ∈ S :=
          ⟨u, hu, (reachable_union_compl_left_iff h₁ F₂ huS w).mp hruw⟩
        exact heH.resolve_right fun he₂ ↦ h₂ e he₂ w hw hwS
      · intro e he₁
        obtain ⟨w, hw, u, hu, hruw⟩ := (isStarForestOn_iff_forall_mem_reachable.mp hF₁).2 e he₁
        exact ⟨Or.inl he₁, w, hw, u, hu, hruw.mono (fromEdgeSet_mono Set.subset_union_left)⟩
    refine ⟨isStarForest_iff.mpr ⟨hsub, hacyc, fun C ↦ ?_⟩, hcomp_eq⟩
    obtain ⟨x, hxC⟩ := C.nonempty_supp
    by_cases hxS : x ∈ S
    · let C₁ := (SimpleGraph.fromEdgeSet F₁).connectedComponentMk x
      have hsupp : C₁.supp = C.supp := by
        ext z; rw [← hxC]
        change (SimpleGraph.fromEdgeSet F₁).connectedComponentMk z = _ ↔
          (SimpleGraph.fromEdgeSet H).connectedComponentMk z = _
        rw [ConnectedComponent.eq, ConnectedComponent.eq,
          reachable_comm (G := SimpleGraph.fromEdgeSet F₁),
          reachable_comm (G := SimpleGraph.fromEdgeSet H)]
        exact (reachable_union_compl_left_iff h₁ F₂ hxS z).symm
      obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := (isStarForest_iff.mp hF₁.1).2.2 C₁
      have hedge_iff : ∀ a b : C.supp, s(a.1, b.1) ∈ F₁ ↔ s(a.1, b.1) ∈ H := by
        intro a b; refine ⟨fun he₁ ↦ Or.inl he₁, fun he ↦ ?_⟩
        have haS : a.1 ∈ S := by
          have haC₁ : a.1 ∈ C₁.supp := hsupp.symm ▸ a.2
          obtain ⟨u, hu, hux⟩ := hxS
          exact ⟨u, hu, hux.trans (ConnectedComponent.exact haC₁.symm)⟩
        exact he.resolve_right fun he₂ ↦ h₂ _ he₂ a.1 (Sym2.mem_mk_left a.1 b.1) haS
      obtain ⟨hρ_C, hao_C⟩ := transport_ao_setEq hsupp hedge_iff s₀ ρ₀ hρ₀ hao₀
      exact ⟨localSetEqIso G hsupp s₀, mapAO (localSetEqIso G hsupp) ρ₀,
        fun z hz ↦ hs₀_le z (hsupp.symm ▸ hz), hρ_C, hao_C⟩
    · let C₂ := (SimpleGraph.fromEdgeSet F₂).connectedComponentMk (⟨x, hxS⟩ : (Sᶜ : Set V))
      have hCD : ∀ z : V, z ∈ C.supp ↔
          ∃ hz : z ∈ (Sᶜ : Set V), (⟨z, hz⟩ : (Sᶜ : Set V)) ∈ C₂.supp := by
        intro z; constructor
        · intro hzC
          have hrz : (SimpleGraph.fromEdgeSet H).Reachable x z :=
            ConnectedComponent.exact (hxC.trans hzC.symm)
          have hzSc : z ∈ (Sᶜ : Set V) := fun hzS ↦ hxS <| by
            obtain ⟨p⟩ := hrz
            exact (walk_stay_in_set h₁ h₂ p).mpr hzS
          exact ⟨hzSc, ConnectedComponent.eq.mpr
            ((reachable_union_compl_right_iff h₁ F₂ ⟨z, hzSc⟩ ⟨x, hxS⟩).mp hrz.symm)⟩
        · rintro ⟨hzSc, hzC₂⟩
          have hrz : (SimpleGraph.fromEdgeSet F₂).Reachable ⟨z, hzSc⟩ ⟨x, hxS⟩ :=
            ConnectedComponent.exact hzC₂
          exact (ConnectedComponent.eq.mpr
            ((reachable_union_compl_right_iff h₁ F₂ ⟨z, hzSc⟩ ⟨x, hxS⟩).mpr hrz)).trans hxC
      obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := (isStarForest_iff.mp hF₂).2.2 C₂
      let ψ := (induceComplSubIso G hCD).symm
      refine ⟨ψ s₀, mapAO ψ ρ₀,
        fun z hz ↦ hs₀_le ⟨z, (hCD z).mp hz |>.1⟩ ((hCD z).mp hz |>.2),
        mapAO_hasUniqueSource ψ hρ₀, ?_⟩
      rw [aoToStableTree_mapAO ψ
        (comapEdgeLinearOrder
          (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (Sᶜ : Set V))))
          (Function.Embedding.subtype (· ∈ C₂.supp)))
        (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ C.supp)))
        (fun e₁ e₂ ↦ by
          rw [comapEdgeLinearOrder_le_iff, comapEdgeLinearOrder_le_iff,
            comapEdgeLinearOrder_le_iff]
          induction e₁ using Sym2.ind with | _ a b =>
          induction e₂ using Sym2.ind with | _ c d => rfl) ρ₀ s₀, hao₀]
      ext e; constructor
      · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b =>
        exact Or.inr ⟨s(a.1, b.1), he', rfl⟩
      · intro he; induction e using Sym2.ind with | _ a b =>
        have haSc : a.1 ∈ (Sᶜ : Set V) := (hCD a.1).mp a.2 |>.1
        have hbSc : b.1 ∈ (Sᶜ : Set V) := (hCD b.1).mp b.2 |>.1
        have he₂ := he.resolve_left fun he₁ ↦ haSc (h₁ _ he₁ a.1 (Sym2.mem_mk_left a.1 b.1))
        obtain ⟨e₀, he₀F₂, hmap⟩ := he₂
        have he₀_eq : s(⟨a.1, haSc⟩, ⟨b.1, hbSc⟩) = e₀ :=
          Sym2.map.injective Subtype.val_injective hmap.symm
        have habF₂ : s(⟨a.1, haSc⟩, ⟨b.1, hbSc⟩) ∈ F₂ := he₀_eq.symm ▸ he₀F₂
        exact ⟨s(ψ.symm a, ψ.symm b), habF₂,
          congrArg₂ (fun x y ↦ s(x, y))
            (ψ.toEquiv.apply_symm_apply a) (ψ.toEquiv.apply_symm_apply b)⟩
  refine Equiv.ofBijective (fun p ↦ ⟨p.1.1 ∪ Sym2.map Subtype.val '' p.2.1, (hbwd p.1 p.2).1⟩)
    ⟨?_, fun H ↦ ⟨⟨⟨compU H.1, (hfwd H).1⟩, ⟨remU H.1, (hfwd H).2⟩⟩,
      Subtype.ext (hunion_eq H.2.subset_edgeSet)⟩⟩
  rintro ⟨F₁, F₂⟩ ⟨F₁', F₂'⟩ h
  have hun : F₁.1 ∪ Sym2.map Subtype.val '' F₂.1 = F₁'.1 ∪ Sym2.map Subtype.val '' F₂'.1 :=
    congrArg Subtype.val h
  have hF₁_eq : F₁ = F₁' := Subtype.ext <| by
    rw [← (hbwd F₁ F₂).2, ← (hbwd F₁' F₂').2, hun]
  subst hF₁_eq
  refine congrArg (Sigma.mk F₁) (Subtype.ext ?_)
  have hmem : ∀ (G₂ : Set (Sym2 ((rootedForestVerts U F₁.1)ᶜ : Set V)))
      (e : Sym2 ((rootedForestVerts U F₁.1)ᶜ : Set V)),
      e ∈ G₂ ↔ Sym2.map Subtype.val e ∈ F₁.1 ∪ Sym2.map Subtype.val '' G₂ := by
    intro G₂ e; constructor
    · exact fun he ↦ Or.inr ⟨e, he, rfl⟩
    · intro hmem_u
      rcases hmem_u with he₁ | ⟨e', he', hmap⟩
      · induction e using Sym2.ind with | _ a b =>
        obtain ⟨u, hu, hall⟩ := F₁.2.reachable_forall_mem_of_mem he₁
        exact (a.2 ⟨u, hu, hall a.1 (Sym2.mem_mk_left a.1 b.1)⟩).elim
      · exact (Sym2.map.injective Subtype.val_injective hmap) ▸ he'
  ext e
  rw [hmem F₂.1 e, hun, ← hmem F₂'.1 e]

/-- Fundamental rooted $\star$-forest expansion of `G.forestPolynomial` across any vertex subset
`U ⊆ V`:
$F_G(X) = \sum_{F \in \mathcal{F}^\star_{G, U}} X^{|F|} F_{G \setminus V_U(F)}(X)$. -/
theorem forestPolynomial_eq_finsum_isStarForestOn [Finite V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) (U : Set V) :
    G.forestPolynomial =
      ∑ᶠ F : {F : Set (Sym2 V) // IsStarForestOn G linV ord U F},
        Polynomial.X ^ F.1.ncard *
          (G.induce (rootedForestVerts U F.1)ᶜ).forestPolynomial := by
  cases nonempty_fintype V; classical
  let _ : Fintype {H : Set (Sym2 V) // IsStarForest G linV ord H} := Fintype.ofFinite _
  let _ : Fintype {F : Set (Sym2 V) // IsStarForestOn G linV ord U F} := Fintype.ofFinite _
  let eqv := splitStarForestOnEquiv G linV ord U
  let Rem (F : {F : Set (Sym2 V) // IsStarForestOn G linV ord U F}) :=
    {F' : Set (Sym2 ((rootedForestVerts U F.1)ᶜ : Set V)) //
      IsStarForest (G.induce (rootedForestVerts U F.1)ᶜ)
        (comapVertexLinearOrder linV (Function.Embedding.subtype _))
        (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) F'}
  let _ (F : {F : Set (Sym2 V) // IsStarForestOn G linV ord U F}) : Fintype (Rem F) :=
    Fintype.ofFinite _
  rw [← starForestPolynomial_eq_forestPolynomial G linV ord, starForestPolynomial_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← eqv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [← starForestPolynomial_eq_forestPolynomial (G.induce (rootedForestVerts U F.1)ᶜ)
    (comapVertexLinearOrder linV (Function.Embedding.subtype _))
    (comapEdgeLinearOrder ord (Function.Embedding.subtype _)),
    starForestPolynomial_def, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F' _ ↦ ?_
  rw [← pow_add]
  congr 1
  change (F.1 ∪ Sym2.map Subtype.val '' F'.1).ncard = F.1.ncard + F'.1.ncard
  have hdisj : Disjoint F.1 (Sym2.map Subtype.val '' F'.1) := by
    rw [Set.disjoint_left]
    rintro e he₁ ⟨e', -, rfl⟩
    induction e' using Sym2.ind with | _ a b =>
    obtain ⟨u, hu, hall⟩ := F.2.reachable_forall_mem_of_mem he₁
    exact a.2 ⟨u, hu, hall a.1 (Sym2.mem_mk_left a.1 b.1)⟩
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- `Polynomial.aeval` form of `forestPolynomial_eq_finsum_isStarForestOn` over any commutative
ring `R`. -/
theorem aeval_forestPolynomial_eq_finsum_isStarForestOn {R : Type*} [Finite V] [CommRing R]
    (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) (U : Set V) (x : R) :
    Polynomial.aeval x G.forestPolynomial =
      ∑ᶠ F : {F : Set (Sym2 V) // IsStarForestOn G linV ord U F},
        x ^ F.1.ncard *
          Polynomial.aeval x (G.induce (rootedForestVerts U F.1)ᶜ).forestPolynomial := by
  let _ : Fintype {F : Set (Sym2 V) // IsStarForestOn G linV ord U F} := Fintype.ofFinite _
  rw [forestPolynomial_eq_finsum_isStarForestOn G linV ord U,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun F _ ↦ by simp

/-- Single-vertex rooted $\star$-tree recurrence for `G.forestPolynomial`:
$F_G(X) = F_{G - v}(X) + \sum_{T \in \mathcal{F}^\star_{G, v},\, |T| \ge 1}
  X^{|T|} F_{G \setminus V(T)}(X)$. -/
theorem forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt [Finite V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) (v : V) :
    G.forestPolynomial = (G.induce ({v}ᶜ : Set V)).forestPolynomial +
      ∑ᶠ T : {T : Set (Sym2 V) // IsStarTreeAt G linV ord v T ∧ 1 ≤ T.ncard},
        Polynomial.X ^ T.1.ncard * (G.induce (rootedTreeVerts v T.1)ᶜ).forestPolynomial := by
  classical
  let _ : Fintype {T : Set (Sym2 V) // IsStarForestOn G linV ord {v} T} := Fintype.ofFinite _
  let _ : Fintype {T : Set (Sym2 V) // IsStarTreeAt G linV ord v T ∧ 1 ≤ T.ncard} :=
    Fintype.ofFinite _
  rw [forestPolynomial_eq_finsum_isStarForestOn G linV ord {v},
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let t₀ : {T : Set (Sym2 V) // IsStarForestOn G linV ord {v} T} :=
    ⟨∅, isStarForestOn_empty G linV ord {v}⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀)]
  have h0 : Polynomial.X ^ t₀.1.ncard *
      (G.induce (rootedForestVerts {v} t₀.1)ᶜ).forestPolynomial =
      (G.induce ({v}ᶜ : Set V)).forestPolynomial := by
    dsimp only [t₀]
    rw [Set.ncard_empty, pow_zero, one_mul, rootedForestVerts_empty_right]
  rw [h0]; congr 1
  let eqv : (Finset.univ.erase t₀) ≃
      {T : Set (Sym2 V) // IsStarTreeAt G linV ord v T ∧ 1 ≤ T.ncard} :=
    { toFun := fun T ↦ ⟨T.1.1, isStarTreeAt_iff.mpr T.1.2, by
        have hne : T.1.1 ≠ ∅ := fun h ↦ (Finset.mem_erase.mp T.2).1 (Subtype.ext h)
        exact Nat.one_le_iff_ne_zero.mpr
          (Set.ncard_ne_zero_of_mem (Set.nonempty_iff_ne_empty.mpr hne).some_mem)⟩
      invFun := fun T ↦ ⟨⟨T.1, isStarTreeAt_iff.mp T.2.1⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by
            have hval : T.1 = ∅ := congrArg Subtype.val h
            have hnc := T.2.2; rw [hval, Set.ncard_empty] at hnc; omega,
          Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_attach (Finset.univ.erase t₀), Finset.attach_eq_univ, ← eqv.sum_comp]
  exact Finset.sum_congr rfl fun T _ ↦ by
    change Polynomial.X ^ T.1.1.ncard *
        (G.induce (rootedForestVerts {v} T.1.1)ᶜ).forestPolynomial = _
    rw [rootedForestVerts_singleton]
    rfl

/-- `Polynomial.aeval` form of `forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt` over any
commutative ring `R`. -/
theorem aeval_forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt {R : Type*} [Finite V]
    [CommRing R] (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (v : V) (x : R) :
    Polynomial.aeval x G.forestPolynomial =
      Polynomial.aeval x (G.induce ({v}ᶜ : Set V)).forestPolynomial +
        ∑ᶠ T : {T : Set (Sym2 V) // IsStarTreeAt G linV ord v T ∧ 1 ≤ T.ncard},
          x ^ T.1.ncard *
            Polynomial.aeval x (G.induce (rootedTreeVerts v T.1)ᶜ).forestPolynomial := by
  let _ : Fintype {T : Set (Sym2 V) // IsStarTreeAt G linV ord v T ∧ 1 ≤ T.ncard} :=
    Fintype.ofFinite _
  rw [forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt G linV ord v,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_add, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun T _ ↦ by simp

end FundamentalRecurrences

end Papers.arxiv_2505_04366
