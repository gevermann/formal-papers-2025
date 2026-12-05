module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.OddIndependence

/-!
# Rooted Forests, Generating Functions, and Claw-Free Mantel Bounds

Foundational definitions and structural lemmas for Section 3 of
Ferenc Bencs and Guus Regts,
*Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
(`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

## Main declarations

- **Predicates & structure**: `IsRootedForestOn`, `IsRootedTreeAt`, `rootedForestVerts`,
  `rootedTreeVerts`, `IsStableRootedForestOn`, `IsStableRootedTreeAt`, `IsLargeRootedTreeAt`,
  `IsRootedTreeAt.isTree_induce`, `IsRootedForestOn.ncard_rootedForestVerts`,
  `IsRootedTreeAt.ncard_rootedTreeVerts`.
- **Generating functions & API**: `rootedTreeGenFun`, `stableRootedTreeGenFun`,
  `largeRootedTreeGenFun`, `iso_rootedTreeGenFun_eq`, `iso_stableRootedTreeGenFun_eq`,
  `iso_largeRootedTreeGenFun_eq`, `largeRootedTreeGenFun_le_rootedTreeGenFun_sub_one`,
  `finsum_isRootedForestOn_le_prod_rootedTreeGenFun`,
  `finsum_isStableRootedForestOn_le_prod_stableRootedTreeGenFun`.
- **Claw-free & Mantel bounds**: `isClawFree_induce`,
  `four_mul_card_edgeFinset_le_sq_of_cliqueFree_three`,
  `four_mul_ncard_indepSet_two_neighborSet_le_sq`,
  `ncard_indepSet_two_neighborSet_le_quarter_sq`,
  `four_mul_card_le_sq_of_forall_indepSet_two_neighborSet`.

## Source correspondence

- `\label{sec:trees}`: rooted forest/tree predicates, stable and `k`-large variants, vertex-edge
  cardinality identities, isomorphism invariance, and forest-to-tree product bounds.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

/-! ### 1. Rooted Forests, Rooted Trees, Stable and Large Variants -/

section Predicates

variable {V : Type*}

/-- An edge set `F` is a **rooted forest on `U`** in `G` ($F \in \mathcal{T}_{G, U}$). -/
@[expose] def IsRootedForestOn (G : SimpleGraph V) (U : Set V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
    (∀ e ∈ F, ∃ w ∈ e, ∃ u ∈ U, (SimpleGraph.fromEdgeSet F).Reachable u w) ∧
    U.Pairwise fun u₁ u₂ ↦ ¬ (SimpleGraph.fromEdgeSet F).Reachable u₁ u₂
lemma isRootedForestOn_def (G : SimpleGraph V) (U : Set V) (F : Set (Sym2 V)) :
    IsRootedForestOn G U F = (F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      (∀ e ∈ F, ∃ w ∈ e, ∃ u ∈ U, (SimpleGraph.fromEdgeSet F).Reachable u w) ∧
      U.Pairwise fun u₁ u₂ ↦ ¬ (SimpleGraph.fromEdgeSet F).Reachable u₁ u₂) := by rfl
@[grind =] lemma isRootedForestOn_iff {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)} :
    IsRootedForestOn G U F ↔ F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      (∀ e ∈ F, ∃ w ∈ e, ∃ u ∈ U, (SimpleGraph.fromEdgeSet F).Reachable u w) ∧
      U.Pairwise fun u₁ u₂ ↦ ¬ (SimpleGraph.fromEdgeSet F).Reachable u₁ u₂ := by rfl

/-- An edge set `F` is a **rooted tree at `v`** in `G` ($F \in \mathcal{T}_{G, v}$). -/
@[expose] def IsRootedTreeAt (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) : Prop :=
  IsRootedForestOn G {v} F
lemma isRootedTreeAt_def (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) :
    IsRootedTreeAt G v F = IsRootedForestOn G {v} F := by rfl
@[grind =] lemma isRootedTreeAt_iff {G : SimpleGraph V} {v : V} {F : Set (Sym2 V)} :
    IsRootedTreeAt G v F ↔ F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      ∀ e ∈ F, ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable v w := by
  simp [isRootedTreeAt_def, isRootedForestOn_def]

/-- The vertex set $V_U(F)$ of the components of `SimpleGraph.fromEdgeSet F` meeting `U`. -/
@[expose] def rootedForestVerts (U : Set V) (F : Set (Sym2 V)) : Set V :=
  {x : V | ∃ u ∈ U, (SimpleGraph.fromEdgeSet F).Reachable u x}
lemma rootedForestVerts_def (U : Set V) (F : Set (Sym2 V)) :
    rootedForestVerts U F = {x : V | ∃ u ∈ U, (SimpleGraph.fromEdgeSet F).Reachable u x} := by
  rfl
@[simp, grind =] lemma mem_rootedForestVerts_iff {U : Set V} {F : Set (Sym2 V)} {x : V} :
    x ∈ rootedForestVerts U F ↔ ∃ u ∈ U, (SimpleGraph.fromEdgeSet F).Reachable u x := by rfl

/-- The vertex set $V(T)$ of the component of `SimpleGraph.fromEdgeSet F` containing `v`. -/
@[expose] def rootedTreeVerts (v : V) (F : Set (Sym2 V)) : Set V :=
  {x : V | (SimpleGraph.fromEdgeSet F).Reachable v x}
lemma rootedTreeVerts_def (v : V) (F : Set (Sym2 V)) :
    rootedTreeVerts v F = {x : V | (SimpleGraph.fromEdgeSet F).Reachable v x} := by rfl
@[simp, grind =] lemma mem_rootedTreeVerts_iff {v : V} {F : Set (Sym2 V)} {x : V} :
    x ∈ rootedTreeVerts v F ↔ (SimpleGraph.fromEdgeSet F).Reachable v x := by rfl
@[simp] lemma rootedForestVerts_singleton (v : V) (F : Set (Sym2 V)) :
    rootedForestVerts {v} F = rootedTreeVerts v F := by ext; simp
lemma self_mem_rootedTreeVerts (v : V) (F : Set (Sym2 V)) : v ∈ rootedTreeVerts v F :=
  Reachable.refl v
lemma subset_rootedForestVerts (U : Set V) (F : Set (Sym2 V)) : U ⊆ rootedForestVerts U F :=
  fun u hu ↦ ⟨u, hu, Reachable.refl u⟩
@[simp] lemma rootedForestVerts_empty_right (U : Set V) : rootedForestVerts U ∅ = U := by
  ext; simp [eq_comm]
@[simp] lemma rootedTreeVerts_empty (v : V) : rootedTreeVerts v ∅ = {v} := by ext; simp [eq_comm]

/-- An edge set `F` is a **stable rooted forest on `U`** in `G` ($F \in \mathcal{S}_{G, U}$). -/
@[expose] def IsStableRootedForestOn (G : SimpleGraph V) (U : Set V) (F : Set (Sym2 V)) : Prop :=
  IsRootedForestOn G U F ∧ ∀ u ∈ U, ∀ k : ℕ, G.IsIndepSet
    {x : V | (SimpleGraph.fromEdgeSet F).Reachable u x ∧ (SimpleGraph.fromEdgeSet F).dist u x = k}
lemma isStableRootedForestOn_def (G : SimpleGraph V) (U : Set V) (F : Set (Sym2 V)) :
    IsStableRootedForestOn G U F = (IsRootedForestOn G U F ∧ ∀ u ∈ U, ∀ k : ℕ, G.IsIndepSet
      {x : V | (SimpleGraph.fromEdgeSet F).Reachable u x ∧
        (SimpleGraph.fromEdgeSet F).dist u x = k}) := by rfl
@[grind =] lemma isStableRootedForestOn_iff {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)} :
    IsStableRootedForestOn G U F ↔ IsRootedForestOn G U F ∧ ∀ u ∈ U, ∀ k : ℕ, G.IsIndepSet
      {x : V | (SimpleGraph.fromEdgeSet F).Reachable u x ∧
        (SimpleGraph.fromEdgeSet F).dist u x = k} := by rfl

/-- An edge set `F` is a **stable rooted tree at `v`** in `G` ($F \in \mathcal{S}_{G, v}$). -/
@[expose] def IsStableRootedTreeAt (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) : Prop :=
  IsStableRootedForestOn G {v} F
lemma isStableRootedTreeAt_def (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) :
    IsStableRootedTreeAt G v F = IsStableRootedForestOn G {v} F := by rfl
@[grind =] lemma isStableRootedTreeAt_iff {G : SimpleGraph V} {v : V} {F : Set (Sym2 V)} :
    IsStableRootedTreeAt G v F ↔ IsRootedTreeAt G v F ∧ ∀ k : ℕ, G.IsIndepSet
      {x : V | (SimpleGraph.fromEdgeSet F).Reachable v x ∧
        (SimpleGraph.fromEdgeSet F).dist v x = k} := by
  simp [isStableRootedTreeAt_def, isStableRootedForestOn_def, isRootedTreeAt_def]

/-- An edge set `F` is a **`k`-large rooted tree at `v`** in `G`
($F \in \mathcal{T}_{G, v; k}$). -/
@[expose] def IsLargeRootedTreeAt (G : SimpleGraph V) (v : V) (k : ℕ) (F : Set (Sym2 V)) : Prop :=
  IsRootedTreeAt G v F ∧ ∃ u : V,
    (SimpleGraph.fromEdgeSet F).Reachable v u ∧ k ≤ (SimpleGraph.fromEdgeSet F).dist v u
lemma isLargeRootedTreeAt_def (G : SimpleGraph V) (v : V) (k : ℕ) (F : Set (Sym2 V)) :
    IsLargeRootedTreeAt G v k F = (IsRootedTreeAt G v F ∧ ∃ u : V,
      (SimpleGraph.fromEdgeSet F).Reachable v u ∧ k ≤ (SimpleGraph.fromEdgeSet F).dist v u) := by
  rfl
@[grind =] lemma isLargeRootedTreeAt_iff {G : SimpleGraph V} {v : V} {k : ℕ} {F : Set (Sym2 V)} :
    IsLargeRootedTreeAt G v k F ↔ IsRootedTreeAt G v F ∧ ∃ u : V,
      (SimpleGraph.fromEdgeSet F).Reachable v u ∧ k ≤ (SimpleGraph.fromEdgeSet F).dist v u := by
  rfl

lemma IsRootedForestOn.subset_edgeSet {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) : F ⊆ G.edgeSet := h.1
lemma IsRootedForestOn.isAcyclic {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) : (SimpleGraph.fromEdgeSet F).IsAcyclic := h.2.1
lemma IsRootedForestOn.pairwise_not_reachable {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) :
    U.Pairwise fun u₁ u₂ ↦ ¬ (SimpleGraph.fromEdgeSet F).Reachable u₁ u₂ := h.2.2.2
lemma IsRootedForestOn.edgeSet_fromEdgeSet {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) : (SimpleGraph.fromEdgeSet F).edgeSet = F := by
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, ← Set.subset_compl_iff_disjoint_right]
  exact h.subset_edgeSet.trans G.edgeSet_subset_compl_diagSet
lemma IsRootedForestOn.fromEdgeSet_le {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) : SimpleGraph.fromEdgeSet F ≤ G :=
  fun _ _ hab ↦ G.mem_edgeSet.mp (h.subset_edgeSet hab.1)
lemma IsRootedForestOn.mono {G₁ G₂ : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (hle : G₁ ≤ G₂) (h : IsRootedForestOn G₁ U F) : IsRootedForestOn G₂ U F :=
  ⟨h.1.trans (edgeSet_mono hle), h.2⟩
lemma IsRootedTreeAt.mono {G₁ G₂ : SimpleGraph V} {v : V} {F : Set (Sym2 V)}
    (hle : G₁ ≤ G₂) (h : IsRootedTreeAt G₁ v F) : IsRootedTreeAt G₂ v F :=
  IsRootedForestOn.mono hle h
lemma IsStableRootedForestOn.isRootedForestOn {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStableRootedForestOn G U F) : IsRootedForestOn G U F := h.1
lemma IsStableRootedTreeAt.isRootedTreeAt {G : SimpleGraph V} {v : V} {F : Set (Sym2 V)}
    (h : IsStableRootedTreeAt G v F) : IsRootedTreeAt G v F := h.1
lemma IsLargeRootedTreeAt.isRootedTreeAt {G : SimpleGraph V} {v : V} {k : ℕ} {F : Set (Sym2 V)}
    (h : IsLargeRootedTreeAt G v k F) : IsRootedTreeAt G v F := h.1
lemma IsLargeRootedTreeAt.mono {G₁ G₂ : SimpleGraph V} {v : V} {k : ℕ} {F : Set (Sym2 V)}
    (hle : G₁ ≤ G₂) (h : IsLargeRootedTreeAt G₁ v k F) : IsLargeRootedTreeAt G₂ v k F :=
  ⟨h.1.mono hle, h.2⟩
lemma IsLargeRootedTreeAt.anti_k {G : SimpleGraph V} {v : V} {k₁ k₂ : ℕ} {F : Set (Sym2 V)}
    (hk : k₁ ≤ k₂) (h : IsLargeRootedTreeAt G v k₂ F) : IsLargeRootedTreeAt G v k₁ F :=
  ⟨h.1, let ⟨u, hu, hd⟩ := h.2; ⟨u, hu, hk.trans hd⟩⟩

@[simp] lemma isRootedForestOn_empty (G : SimpleGraph V) (U : Set V) : IsRootedForestOn G U ∅ :=
  ⟨Set.empty_subset _, by simp, fun _ h ↦ False.elim h,
    fun _ _ _ _ hne hr ↦ hne (by simpa using hr)⟩
@[simp] lemma isRootedTreeAt_empty (G : SimpleGraph V) (v : V) : IsRootedTreeAt G v ∅ :=
  isRootedForestOn_empty G {v}
@[simp] lemma isStableRootedForestOn_empty (G : SimpleGraph V) (U : Set V) :
    IsStableRootedForestOn G U ∅ := by
  refine ⟨isRootedForestOn_empty G U, fun u _ k x hx y hy hxy ↦ False.elim (hxy ?_)⟩
  simp only [fromEdgeSet_empty, reachable_bot, Set.mem_ofPred_eq] at hx hy
  exact hx.1.symm.trans hy.1
@[simp] lemma isStableRootedTreeAt_empty (G : SimpleGraph V) (v : V) :
    IsStableRootedTreeAt G v ∅ := isStableRootedForestOn_empty G {v}
@[simp] lemma isLargeRootedTreeAt_zero_iff {G : SimpleGraph V} {v : V} {F : Set (Sym2 V)} :
    IsLargeRootedTreeAt G v 0 F ↔ IsRootedTreeAt G v F :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, v, Reachable.refl v, Nat.zero_le _⟩⟩
lemma not_isLargeRootedTreeAt_empty_of_pos (G : SimpleGraph V) (v : V) {k : ℕ} (hk : 0 < k) :
    ¬ IsLargeRootedTreeAt G v k ∅ := by
  rintro ⟨-, u, hu, hd⟩
  simp only [fromEdgeSet_empty, reachable_bot] at hu; subst hu; simp at hd; omega
@[simp] lemma isLargeRootedTreeAt_empty_iff {G : SimpleGraph V} {v : V} {k : ℕ} :
    IsLargeRootedTreeAt G v k ∅ ↔ k = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · exact ⟨fun h ↦ False.elim (not_isLargeRootedTreeAt_empty_of_pos G v hk h), fun h ↦ by omega⟩

lemma IsRootedForestOn.reachable_forall_mem_of_mem {G : SimpleGraph V} {U : Set V}
    {F : Set (Sym2 V)} (h : IsRootedForestOn G U F) {e : Sym2 V} (he : e ∈ F) :
    ∃ u ∈ U, ∀ z ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u z := by
  obtain ⟨w, hw, u, hu, hrw⟩ := h.2.2.1 e he; refine ⟨u, hu, fun z hz ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
  have hadjF : (SimpleGraph.fromEdgeSet F).Adj a b :=
    ⟨he, (G.mem_edgeSet.mp (h.subset_edgeSet he)).ne⟩
  simp only [Sym2.mem_iff] at hw hz
  rcases hw with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | exact hrw | exact hrw.trans hadjF.reachable | exact hrw.trans hadjF.symm.reachable

lemma IsRootedTreeAt.reachable_of_mem_edge {G : SimpleGraph V} {v : V} {F : Set (Sym2 V)}
    (h : IsRootedTreeAt G v F) {e : Sym2 V} (he : e ∈ F) {z : V} (hz : z ∈ e) :
    (SimpleGraph.fromEdgeSet F).Reachable v z := by
  obtain ⟨u, hu, hall⟩ := IsRootedForestOn.reachable_forall_mem_of_mem h he
  exact (Set.mem_singleton_iff.mp hu) ▸ hall z hz

end Predicates

/-! ### 2. Induced Tree Structure and Vertex-Edge Cardinality Formulas -/

section StructureAndCardinality

variable {V : Type*}

private lemma walk_reachable_of_mem_support {H : SimpleGraph V} {a b z : V} (p : H.Walk a b)
    (hz : z ∈ p.support) : H.Reachable a z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; rfl
  | cons hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ Reachable.refl _) fun h ↦ hadj.reachable.trans (ih h)

private lemma reachable_induce_rootedForestVerts_iff {U : Set V} {F : Set (Sym2 V)}
    (x y : rootedForestVerts U F) :
    ((SimpleGraph.fromEdgeSet F).induce (rootedForestVerts U F)).Reachable x y ↔
      (SimpleGraph.fromEdgeSet F).Reachable x.1 y.1 := by
  refine ⟨fun ⟨p⟩ ↦ ⟨p.map (Embedding.induce _).toHom⟩, fun ⟨p⟩ ↦ ?_⟩
  obtain ⟨u, hu, hux⟩ := x.2
  exact ⟨p.induce (rootedForestVerts U F)
    fun z hz ↦ ⟨u, hu, hux.trans (walk_reachable_of_mem_support p hz)⟩⟩

private lemma image_edgeSet_induce_rootedForestVerts {G : SimpleGraph V} {U : Set V}
    {F : Set (Sym2 V)} (h : IsRootedForestOn G U F) :
    Sym2.map Subtype.val '' ((SimpleGraph.fromEdgeSet F).induce (rootedForestVerts U F)).edgeSet =
      F := by
  apply Set.Subset.antisymm
  · rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ a b =>
    exact (((SimpleGraph.fromEdgeSet F).induce _).mem_edgeSet.mp he).1
  · intro e he; induction e using Sym2.ind with | _ a b =>
    obtain ⟨u, hu, hall⟩ := h.reachable_forall_mem_of_mem he
    exact ⟨s(⟨a, u, hu, hall a (Sym2.mem_mk_left a b)⟩,
      ⟨b, u, hu, hall b (Sym2.mem_mk_right a b)⟩),
      ((SimpleGraph.fromEdgeSet F).induce _).mem_edgeSet.mpr
        ⟨he, (G.mem_edgeSet.mp (h.subset_edgeSet he)).ne⟩, rfl⟩

private noncomputable def rootedForestComponentEquiv {G : SimpleGraph V} {U : Set V}
    {F : Set (Sym2 V)} (h : IsRootedForestOn G U F) :
    U ≃ ((SimpleGraph.fromEdgeSet F).induce (rootedForestVerts U F)).ConnectedComponent :=
  Equiv.ofBijective
    (fun u ↦ ((SimpleGraph.fromEdgeSet F).induce (rootedForestVerts U F)).connectedComponentMk
      ⟨u.1, subset_rootedForestVerts U F u.2⟩)
    ⟨fun u₁ u₂ heq ↦ by
      have hr := (reachable_induce_rootedForestVerts_iff _ _).mp (ConnectedComponent.exact heq)
      by_contra hne; exact h.pairwise_not_reachable u₁.2 u₂.2 (Subtype.coe_ne_coe.mpr hne) hr,
    fun c ↦ by
      obtain ⟨x, rfl⟩ := c.exists_rep; obtain ⟨u, hu, hux⟩ := x.2
      exact ⟨⟨u, hu⟩,
        ConnectedComponent.sound ((reachable_induce_rootedForestVerts_iff _ _).mpr hux)⟩⟩

/-- For any rooted tree `F` at `v` in `G`, the subgraph of `SimpleGraph.fromEdgeSet F` induced on
`rootedTreeVerts v F` is a tree. -/
theorem IsRootedTreeAt.isTree_induce {G : SimpleGraph V} {v : V} {F : Set (Sym2 V)}
    (h : IsRootedTreeAt G v F) :
    ((SimpleGraph.fromEdgeSet F).induce (rootedTreeVerts v F)).IsTree where
  isAcyclic := h.isAcyclic.induce _
  connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨v, self_mem_rootedTreeVerts v F⟩, fun y ↦ ?_⟩; obtain ⟨p⟩ := y.2
    exact ⟨p.induce (rootedTreeVerts v F) fun z hz ↦ walk_reachable_of_mem_support p hz⟩

/-- On a finite vertex type, a rooted forest `F` on `U` spans `F.ncard + U.ncard` vertices in
`rootedForestVerts U F`. -/
theorem IsRootedForestOn.ncard_rootedForestVerts [Finite V] {G : SimpleGraph V} {U : Set V}
    {F : Set (Sym2 V)} (h : IsRootedForestOn G U F) :
    (rootedForestVerts U F).ncard = F.ncard + U.ncard := by
  have hsum :=
    (h.isAcyclic.induce (rootedForestVerts U F)).ncard_edgeSet_add_card_connectedComponent
  have hedge :
      ((SimpleGraph.fromEdgeSet F).induce (rootedForestVerts U F)).edgeSet.ncard = F.ncard := by
    conv_rhs => rw [← image_edgeSet_induce_rootedForestVerts h,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hcomp :
      Nat.card ((SimpleGraph.fromEdgeSet F).induce (rootedForestVerts U F)).ConnectedComponent =
        U.ncard := by rw [← Nat.card_congr (rootedForestComponentEquiv h), Nat.card_coe_set_eq]
  rw [Nat.card_coe_set_eq] at hsum; omega

/-- On a finite vertex type, a rooted tree `F` at `v` spans `F.ncard + 1` vertices. -/
theorem IsRootedTreeAt.ncard_rootedTreeVerts [Finite V] {G : SimpleGraph V} {v : V}
    {F : Set (Sym2 V)} (h : IsRootedTreeAt G v F) : (rootedTreeVerts v F).ncard = F.ncard + 1 := by
  have h' := IsRootedForestOn.ncard_rootedForestVerts h
  rwa [rootedForestVerts_singleton, Set.ncard_singleton] at h'

private def rootedForestComp (u : V) (F : Set (Sym2 V)) : Set (Sym2 V) :=
  {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w}
private lemma rootedForestComp_subset (u : V) (F : Set (Sym2 V)) : rootedForestComp u F ⊆ F :=
  fun _ he ↦ he.1

private lemma walk_transfer_rootedForestComp {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) {u x : V} (p : (SimpleGraph.fromEdgeSet F).Walk u x) :
    ∀ e ∈ p.edges, e ∈ (SimpleGraph.fromEdgeSet (rootedForestComp u F)).edgeSet := by
  intro e he; have heF : e ∈ F := h.edgeSet_fromEdgeSet ▸ p.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨⟨heF, ?_⟩, G.edgeSet_subset_compl_diagSet (h.subset_edgeSet heF)⟩
  induction e using Sym2.ind with | _ a b =>
  exact ⟨a, Sym2.mem_mk_left a b,
    walk_reachable_of_mem_support p (p.fst_mem_support_of_mem_edges he)⟩

private lemma reachable_rootedForestComp_iff {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) (u x : V) :
    (SimpleGraph.fromEdgeSet (rootedForestComp u F)).Reachable u x ↔
      (SimpleGraph.fromEdgeSet F).Reachable u x :=
  ⟨fun hr ↦ hr.mono (fromEdgeSet_mono (rootedForestComp_subset u F)),
    fun ⟨p⟩ ↦ ⟨p.transfer _ (walk_transfer_rootedForestComp h p)⟩⟩

private lemma dist_rootedForestComp_eq {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) (u x : V) :
    (SimpleGraph.fromEdgeSet (rootedForestComp u F)).dist u x =
      (SimpleGraph.fromEdgeSet F).dist u x := by
  by_cases hr : (SimpleGraph.fromEdgeSet F).Reachable u x
  · have hr' := (reachable_rootedForestComp_iff h u x).mpr hr; apply le_antisymm
    · obtain ⟨p, _, hp⟩ := hr.exists_path_of_dist
      exact (dist_le (p.transfer _ (walk_transfer_rootedForestComp h p))).trans_eq
        ((p.length_transfer _).trans hp)
    · obtain ⟨q, _, hq⟩ := hr'.exists_path_of_dist
      exact (dist_le (q.map (Hom.ofLE (fromEdgeSet_mono (rootedForestComp_subset u F))))).trans_eq
        (by simpa using hq)
  · have hr' : ¬ (SimpleGraph.fromEdgeSet (rootedForestComp u F)).Reachable u x :=
      fun hc ↦ hr ((reachable_rootedForestComp_iff h u x).mp hc)
    rw [dist_eq_zero_of_not_reachable hr', dist_eq_zero_of_not_reachable hr]

private lemma isRootedTreeAt_comp {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) (u : V) : IsRootedTreeAt G u (rootedForestComp u F) := by
  rw [isRootedTreeAt_iff]
  refine ⟨(rootedForestComp_subset u F).trans h.subset_edgeSet,
    h.isAcyclic.anti (fromEdgeSet_mono (rootedForestComp_subset u F)), fun e he ↦ ?_⟩
  obtain ⟨w, hw, hr⟩ := he.2; exact ⟨w, hw, (reachable_rootedForestComp_iff h u w).mpr hr⟩

private lemma isStableRootedTreeAt_comp {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsStableRootedForestOn G U F) {u : V} (hu : u ∈ U) :
    IsStableRootedTreeAt G u (rootedForestComp u F) := by
  rw [isStableRootedTreeAt_iff]; refine ⟨isRootedTreeAt_comp h.1 u, fun k ↦ ?_⟩
  convert h.2 u hu k using 1; ext x
  simp [reachable_rootedForestComp_iff h.1 u x, dist_rootedForestComp_eq h.1 u x]

private lemma biUnion_rootedForestComp {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) : (⋃ u ∈ U, rootedForestComp u F) = F := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun u _ ↦ rootedForestComp_subset u F)
    fun e he ↦ ?_
  obtain ⟨w, hw, u, hu, hr⟩ := h.2.2.1 e he; exact Set.mem_iUnion₂.mpr ⟨u, hu, he, w, hw, hr⟩

private lemma pairwiseDisjoint_rootedForestComp {G : SimpleGraph V} {U : Set V} {F : Set (Sym2 V)}
    (h : IsRootedForestOn G U F) : U.PairwiseDisjoint fun u ↦ rootedForestComp u F := by
  intro u₁ hu₁ u₂ hu₂ hne; change Disjoint _ _; rw [Set.disjoint_left]
  rintro e ⟨he, w₁, hw₁, hr₁⟩ ⟨-, w₂, hw₂, hr₂⟩
  obtain ⟨_, -, hall⟩ := h.reachable_forall_mem_of_mem he
  exact h.pairwise_not_reachable hu₁ hu₂ hne
    (hr₁.trans (((hall w₁ hw₁).symm.trans (hall w₂ hw₂)).trans hr₂.symm))

end StructureAndCardinality

/-! ### 3. Generating Functions, Isomorphism Invariance, and Monotonicity -/

section GeneratingFunctions

variable {V W : Type*}

/-- The **rooted tree generating function**
$T_{G, v}(x) = \sum_{F \in \mathcal{T}_{G, v}} x^{|F|}$. -/
@[expose] noncomputable def rootedTreeGenFun (G : SimpleGraph V) (v : V) (x : ℝ) : ℝ :=
  ∑ᶠ F : {F : Set (Sym2 V) // IsRootedTreeAt G v F}, x ^ (F : Set (Sym2 V)).ncard
lemma rootedTreeGenFun_def (G : SimpleGraph V) (v : V) (x : ℝ) :
    rootedTreeGenFun G v x =
      ∑ᶠ F : {F : Set (Sym2 V) // IsRootedTreeAt G v F}, x ^ (F : Set (Sym2 V)).ncard := by
  rfl

/-- The **stable rooted tree generating function**
$S_{G, v}(x) = \sum_{F \in \mathcal{S}_{G, v}} x^{|F|}$. -/
@[expose] noncomputable def stableRootedTreeGenFun (G : SimpleGraph V) (v : V) (x : ℝ) : ℝ :=
  ∑ᶠ F : {F : Set (Sym2 V) // IsStableRootedTreeAt G v F}, x ^ (F : Set (Sym2 V)).ncard
lemma stableRootedTreeGenFun_def (G : SimpleGraph V) (v : V) (x : ℝ) :
    stableRootedTreeGenFun G v x =
      ∑ᶠ F : {F : Set (Sym2 V) // IsStableRootedTreeAt G v F}, x ^ (F : Set (Sym2 V)).ncard := by
  rfl

/-- The **`k`-large rooted tree generating function**
$T_{G, v; k}(x) = \sum_{F \in \mathcal{T}_{G, v; k}} x^{|F|}$. -/
@[expose] noncomputable def largeRootedTreeGenFun (G : SimpleGraph V) (v : V) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ᶠ F : {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F}, x ^ (F : Set (Sym2 V)).ncard
lemma largeRootedTreeGenFun_def (G : SimpleGraph V) (v : V) (k : ℕ) (x : ℝ) :
    largeRootedTreeGenFun G v k x =
      ∑ᶠ F : {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F}, x ^ (F : Set (Sym2 V)).ncard := by
  rfl

private def fromEdgeSetIsoOfEquiv (e : V ≃ W) (F : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet F ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' F) where
  toEquiv := e
  map_rel_iff' {x y} := by
    simp only [fromEdgeSet_adj, e.injective.ne_iff]; refine and_congr_left fun _ ↦ ?_
    change Sym2.map e s(x, y) ∈ Sym2.map e '' F ↔ s(x, y) ∈ F
    exact (Sym2.map.injective e.injective).mem_set_image

private lemma isRootedForestOn_image_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {U : Set V} {F : Set (Sym2 V)} (h : IsRootedForestOn G U F) :
    IsRootedForestOn H (e '' U) (Sym2.map e '' F) := by
  let φ := fromEdgeSetIsoOfEquiv e.toEquiv F
  refine ⟨?_, φ.isAcyclic_iff.mp h.isAcyclic, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; induction f using Sym2.ind with | _ a b =>
    exact H.mem_edgeSet.mpr (e.map_adj_iff.mpr (G.mem_edgeSet.mp (h.subset_edgeSet hf)))
  · rintro _ ⟨f, hf, rfl⟩; obtain ⟨w, hw, u, hu, hr⟩ := h.2.2.1 f hf
    refine ⟨e w, ?_, e u, ⟨u, hu, rfl⟩, φ.reachable_iff.mpr hr⟩
    induction f using Sym2.ind with | _ a b => simpa using hw
  · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne hr
    exact h.pairwise_not_reachable hu₁ hu₂ (fun h12 ↦ hne (congrArg e h12)) (φ.reachable_iff.mp hr)

lemma iso_isRootedForestOn_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {U : Set V} {F : Set (Sym2 V)} :
    IsRootedForestOn H (e '' U) (Sym2.map e '' F) ↔ IsRootedForestOn G U F := by
  refine ⟨fun h ↦ ?_, isRootedForestOn_image_of_iso e⟩
  have h' := isRootedForestOn_image_of_iso e.symm h
  have hU : e.symm '' (e '' U) = U := by ext; simp
  have hF : Sym2.map e.symm '' (Sym2.map e '' F) = F := by
    ext; simp [← Set.image_comp, Sym2.map_map]
  rwa [hU, hF] at h'

lemma iso_isRootedTreeAt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} {F : Set (Sym2 V)} :
    IsRootedTreeAt H (e v) (Sym2.map e '' F) ↔ IsRootedTreeAt G v F := by
  simpa [isRootedTreeAt_def] using iso_isRootedForestOn_iff e (U := {v}) (F := F)

private lemma isStableRootedForestOn_image_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {U : Set V} {F : Set (Sym2 V)} (h : IsStableRootedForestOn G U F) :
    IsStableRootedForestOn H (e '' U) (Sym2.map e '' F) := by
  let φ := fromEdgeSetIsoOfEquiv e.toEquiv F; refine ⟨isRootedForestOn_image_of_iso e h.1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ k x hx y hy hxy hadj
  obtain ⟨x', rfl⟩ : ∃ x', e x' = x := ⟨e.symm x, e.apply_symm_apply x⟩
  obtain ⟨y', rfl⟩ : ∃ y', e y' = y := ⟨e.symm y, e.apply_symm_apply y⟩
  exact h.2 u hu k ⟨φ.reachable_iff.mp hx.1, (φ.dist_eq u x').symm.trans hx.2⟩
    ⟨φ.reachable_iff.mp hy.1, (φ.dist_eq u y').symm.trans hy.2⟩
    (fun heq ↦ hxy (congrArg e heq)) (e.map_adj_iff.mp hadj)

lemma iso_isStableRootedTreeAt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} {F : Set (Sym2 V)} :
    IsStableRootedTreeAt H (e v) (Sym2.map e '' F) ↔ IsStableRootedTreeAt G v F := by
  rw [isStableRootedTreeAt_def, isStableRootedTreeAt_def, ← Set.image_singleton]
  refine ⟨fun h ↦ ?_, isStableRootedForestOn_image_of_iso e⟩
  have h' := isStableRootedForestOn_image_of_iso e.symm h
  have hU : e.symm '' (e '' {v}) = {v} := by ext; simp
  have hF : Sym2.map e.symm '' (Sym2.map e '' F) = F := by
    ext; simp [← Set.image_comp, Sym2.map_map]
  rwa [hU, hF] at h'

lemma iso_isLargeRootedTreeAt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} {k : ℕ} {F : Set (Sym2 V)} :
    IsLargeRootedTreeAt H (e v) k (Sym2.map e '' F) ↔ IsLargeRootedTreeAt G v k F := by
  let φ := fromEdgeSetIsoOfEquiv e.toEquiv F
  rw [isLargeRootedTreeAt_def, isLargeRootedTreeAt_def, iso_isRootedTreeAt_iff e]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, hr, hd⟩ ↦ ?_, fun ⟨u, hr, hd⟩ ↦ ?_⟩
  · refine ⟨e.symm w, φ.reachable_iff.mp (by simpa [φ, fromEdgeSetIsoOfEquiv] using hr), ?_⟩
    have hdist : (SimpleGraph.fromEdgeSet (Sym2.map e '' F)).dist (e v) w =
        (SimpleGraph.fromEdgeSet F).dist v (e.symm w) := by
      simpa [φ, fromEdgeSetIsoOfEquiv] using φ.dist_eq v (e.symm w)
    exact hdist ▸ hd
  · exact ⟨e u, φ.reachable_iff.mpr hr, (φ.dist_eq v u).symm ▸ hd⟩

private lemma finsum_pow_ncard_eq_of_equiv (e : V ≃ W) {P : Set (Sym2 V) → Prop}
    {Q : Set (Sym2 W) → Prop} (hPQ : ∀ F, P F ↔ Q (Sym2.map e '' F)) (x : ℝ) :
    (∑ᶠ F : {F : Set (Sym2 V) // P F}, x ^ (F : Set (Sym2 V)).ncard) =
      ∑ᶠ F' : {F' : Set (Sym2 W) // Q F'}, x ^ (F' : Set (Sym2 W)).ncard := by
  let edgeEqv : Set (Sym2 V) ≃ Set (Sym2 W) :=
    { toFun := fun F ↦ Sym2.map e '' F, invFun := fun F' ↦ Sym2.map e.symm '' F',
      left_inv := fun F ↦ by ext; simp [← Set.image_comp, Sym2.map_map],
      right_inv := fun F' ↦ by ext; simp [← Set.image_comp, Sym2.map_map] }
  rw [← finsum_comp_equiv (edgeEqv.subtypeEquiv hPQ)]
  exact finsum_congr fun F ↦ by
    change x ^ F.1.ncard = x ^ (Sym2.map e '' F.1).ncard
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- Graph isomorphisms preserve the rooted tree generating function $T_{G, v}(x)$. -/
theorem iso_rootedTreeGenFun_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (x : ℝ) : rootedTreeGenFun G v x = rootedTreeGenFun H (e v) x :=
  finsum_pow_ncard_eq_of_equiv e.toEquiv (fun _ ↦ (iso_isRootedTreeAt_iff e).symm) x
/-- Graph isomorphisms preserve the stable rooted tree generating function $S_{G, v}(x)$. -/
theorem iso_stableRootedTreeGenFun_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (x : ℝ) : stableRootedTreeGenFun G v x = stableRootedTreeGenFun H (e v) x :=
  finsum_pow_ncard_eq_of_equiv e.toEquiv (fun _ ↦ (iso_isStableRootedTreeAt_iff e).symm) x
/-- Graph isomorphisms preserve the `k`-large rooted tree generating function $T_{G, v; k}(x)$. -/
theorem iso_largeRootedTreeGenFun_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (k : ℕ) (x : ℝ) : largeRootedTreeGenFun G v k x = largeRootedTreeGenFun H (e v) k x :=
  finsum_pow_ncard_eq_of_equiv e.toEquiv (fun _ ↦ (iso_isLargeRootedTreeAt_iff e).symm) x

/-- At `k = 0`, the `k`-large rooted tree generating function coincides with `rootedTreeGenFun`. -/
@[simp] theorem largeRootedTreeGenFun_zero_eq_rootedTreeGenFun (G : SimpleGraph V) (v : V)
    (x : ℝ) : largeRootedTreeGenFun G v 0 x = rootedTreeGenFun G v x := by
  rw [largeRootedTreeGenFun_def, rootedTreeGenFun_def,
    ← finsum_comp_equiv (Equiv.subtypeEquivRight fun _ ↦ isLargeRootedTreeAt_zero_iff)]
  rfl

private lemma finsum_pow_ncard_nonneg [Finite V] (P : Set (Sym2 V) → Prop) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∑ᶠ F : {F : Set (Sym2 V) // P F}, x ^ (F : Set (Sym2 V)).ncard := by
  let _ : Fintype {F : Set (Sym2 V) // P F} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]; exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx _

private lemma one_le_finsum_pow_ncard [Finite V] {P : Set (Sym2 V) → Prop} (h0 : P ∅)
    {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ ∑ᶠ F : {F : Set (Sym2 V) // P F}, x ^ (F : Set (Sym2 V)).ncard := by
  let _ : Fintype {F : Set (Sym2 V) // P F} := Fintype.ofFinite _
  let z : {F : Set (Sym2 V) // P F} := ⟨∅, h0⟩
  let g : {F : Set (Sym2 V) // P F} → ℝ := fun F ↦ x ^ (F : Set (Sym2 V)).ncard
  rw [finsum_eq_sum_of_fintype]; have hterm : g z = 1 := by simp [g, z]
  rw [← hterm]; exact Finset.single_le_sum (f := g) (fun _ _ ↦ pow_nonneg hx _) (Finset.mem_univ z)

private lemma finsum_pow_ncard_mono [Finite V] (P : Set (Sym2 V) → Prop) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∑ᶠ F : {F : Set (Sym2 V) // P F}, x ^ (F : Set (Sym2 V)).ncard) ≤
      ∑ᶠ F : {F : Set (Sym2 V) // P F}, y ^ (F : Set (Sym2 V)).ncard := by
  let _ : Fintype {F : Set (Sym2 V) // P F} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ hx hxy _

private lemma finsum_subtype_le_of_imp {α : Type*} [Finite α] {P Q : α → Prop} {f : α → ℝ}
    (himp : ∀ a, P a → Q a) (hf : ∀ a, Q a → 0 ≤ f a) :
    (∑ᶠ x : {a // P a}, f x.1) ≤ ∑ᶠ y : {a // Q a}, f y.1 := by
  classical
  let _ : Fintype {a // P a} := Fintype.ofFinite _; let _ : Fintype {a // Q a} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let emb : {a // P a} ↪ {a // Q a} :=
    ⟨fun x ↦ ⟨x.1, himp x.1 x.2⟩, fun a b h ↦ by cases a; cases b; cases h; rfl⟩
  let g : {a // Q a} → ℝ := fun y ↦ f y.1
  calc ∑ x : {a // P a}, f x.1 = ∑ x : {a // P a}, g (emb x) := rfl
    _ = ∑ y ∈ Finset.univ.map emb, g y := (Finset.sum_map Finset.univ emb g).symm
    _ ≤ ∑ y : {a // Q a}, g y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦ hf y.1 y.2

/-- Nonnegativity of `rootedTreeGenFun` for `0 ≤ x`. -/
theorem rootedTreeGenFun_nonneg [Finite V] (G : SimpleGraph V) (v : V) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rootedTreeGenFun G v x := finsum_pow_ncard_nonneg _ hx
/-- Nonnegativity of `stableRootedTreeGenFun` for `0 ≤ x`. -/
theorem stableRootedTreeGenFun_nonneg [Finite V] (G : SimpleGraph V) (v : V) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ stableRootedTreeGenFun G v x := finsum_pow_ncard_nonneg _ hx
/-- Nonnegativity of `largeRootedTreeGenFun` for `0 ≤ x`. -/
theorem largeRootedTreeGenFun_nonneg [Finite V] (G : SimpleGraph V) (v : V) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ largeRootedTreeGenFun G v k x := finsum_pow_ncard_nonneg _ hx
/-- Lower bound `1 ≤ T_{G, v}(x)` from the empty rooted tree for `0 ≤ x`. -/
theorem one_le_rootedTreeGenFun [Finite V] (G : SimpleGraph V) (v : V) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ rootedTreeGenFun G v x := one_le_finsum_pow_ncard (isRootedTreeAt_empty G v) hx
/-- Lower bound `1 ≤ S_{G, v}(x)` from the empty stable rooted tree for `0 ≤ x`. -/
theorem one_le_stableRootedTreeGenFun [Finite V] (G : SimpleGraph V) (v : V) {x : ℝ}
    (hx : 0 ≤ x) : 1 ≤ stableRootedTreeGenFun G v x :=
  one_le_finsum_pow_ncard (isStableRootedTreeAt_empty G v) hx
/-- Monotonicity of `rootedTreeGenFun` in `x ≥ 0`. -/
theorem rootedTreeGenFun_mono [Finite V] (G : SimpleGraph V) (v : V) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : rootedTreeGenFun G v x ≤ rootedTreeGenFun G v y :=
  finsum_pow_ncard_mono _ hx hxy
/-- Monotonicity of `stableRootedTreeGenFun` in `x ≥ 0`. -/
theorem stableRootedTreeGenFun_mono [Finite V] (G : SimpleGraph V) (v : V) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : stableRootedTreeGenFun G v x ≤ stableRootedTreeGenFun G v y :=
  finsum_pow_ncard_mono _ hx hxy
/-- Monotonicity of `largeRootedTreeGenFun` in `x ≥ 0`. -/
theorem largeRootedTreeGenFun_mono [Finite V] (G : SimpleGraph V) (v : V) (k : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : largeRootedTreeGenFun G v k x ≤ largeRootedTreeGenFun G v k y :=
  finsum_pow_ncard_mono _ hx hxy
/-- For `0 ≤ x`, $S_{G, v}(x) \le T_{G, v}(x)$. -/
theorem stableRootedTreeGenFun_le_rootedTreeGenFun [Finite V] (G : SimpleGraph V) (v : V)
    {x : ℝ} (hx : 0 ≤ x) : stableRootedTreeGenFun G v x ≤ rootedTreeGenFun G v x :=
  finsum_subtype_le_of_imp (fun _ h ↦ h.isRootedTreeAt) (fun _ _ ↦ pow_nonneg hx _)
/-- Monotonicity of `rootedTreeGenFun` with respect to graph inclusion for `0 ≤ x`. -/
theorem rootedTreeGenFun_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (v : V) {x : ℝ} (hx : 0 ≤ x) : rootedTreeGenFun G₁ v x ≤ rootedTreeGenFun G₂ v x :=
  finsum_subtype_le_of_imp (fun _ h ↦ h.mono hle) (fun _ _ ↦ pow_nonneg hx _)
/-- Monotonicity of `largeRootedTreeGenFun` with respect to graph inclusion for `0 ≤ x`. -/
theorem largeRootedTreeGenFun_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (v : V) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    largeRootedTreeGenFun G₁ v k x ≤ largeRootedTreeGenFun G₂ v k x :=
  finsum_subtype_le_of_imp (fun _ h ↦ h.mono hle) (fun _ _ ↦ pow_nonneg hx _)
/-- Antitonicity of `largeRootedTreeGenFun` in `k` for `0 ≤ x`. -/
theorem largeRootedTreeGenFun_anti_k [Finite V] (G : SimpleGraph V) (v : V) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {x : ℝ} (hx : 0 ≤ x) :
    largeRootedTreeGenFun G v k₂ x ≤ largeRootedTreeGenFun G v k₁ x :=
  finsum_subtype_le_of_imp (fun _ h ↦ h.anti_k hk) (fun _ _ ↦ pow_nonneg hx _)

/-- For `1 ≤ k` and `0 ≤ x`, $T_{G, v; k}(x) \le T_{G, v}(x) - 1$. -/
theorem largeRootedTreeGenFun_le_rootedTreeGenFun_sub_one [Finite V] (G : SimpleGraph V) (v : V)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    largeRootedTreeGenFun G v k x ≤ rootedTreeGenFun G v x - 1 := by
  classical
  let _ : Fintype {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F} := Fintype.ofFinite _
  let _ : Fintype {F : Set (Sym2 V) // IsRootedTreeAt G v F} := Fintype.ofFinite _
  rw [le_sub_iff_add_le, largeRootedTreeGenFun_def, rootedTreeGenFun_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let e₀ : {F : Set (Sym2 V) // IsRootedTreeAt G v F} := ⟨∅, isRootedTreeAt_empty G v⟩
  let emb : {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F} ↪
      {F : Set (Sym2 V) // IsRootedTreeAt G v F} :=
    ⟨fun F ↦ ⟨F.1, F.2.1⟩, fun a b h ↦ by cases a; cases b; cases h; rfl⟩
  have hnotMem : e₀ ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro F hF; have hempty : F.1 = ∅ := congrArg Subtype.val hF
    exact not_isLargeRootedTreeAt_empty_of_pos G v hk (hempty ▸ F.2)
  let g : {F : Set (Sym2 V) // IsRootedTreeAt G v F} → ℝ := fun F ↦ x ^ (F : Set (Sym2 V)).ncard
  have h0 : g e₀ = 1 := by simp [g, e₀]
  calc (∑ F : {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F}, g (emb F)) + 1
      = (∑ F ∈ Finset.univ.map emb, g F) + g e₀ := by
          rw [(Finset.sum_map Finset.univ emb g).symm, h0]
    _ = ∑ F ∈ insert e₀ (Finset.univ.map emb), g F := by rw [Finset.sum_insert hnotMem, add_comm]
    _ ≤ ∑ F : {F : Set (Sym2 V) // IsRootedTreeAt G v F}, g F :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ pow_nonneg hx _

lemma isRootedTreeAt_iff_eq_empty_of_forall_not_adj {G : SimpleGraph V} {v : V}
    (hv : ∀ w, ¬ G.Adj v w) {F : Set (Sym2 V)} : IsRootedTreeAt G v F ↔ F = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_,
    fun h ↦ h ▸ isRootedTreeAt_empty G v⟩
  induction e using Sym2.ind with | _ a b =>
  have hadjG : G.Adj a b := G.mem_edgeSet.mp (h.subset_edgeSet he)
  obtain ⟨z, hze, hzv⟩ : ∃ z ∈ s(a, b), z ≠ v := by
    by_cases hav : a = v
    · exact ⟨b, Sym2.mem_mk_right a b, fun hbv ↦ hadjG.ne (hav.trans hbv.symm)⟩
    · exact ⟨a, Sym2.mem_mk_left a b, hav⟩
  obtain ⟨p⟩ := h.reachable_of_mem_edge he hze
  cases p with
  | nil => exact hzv rfl
  | cons hadjF _ => exact hv _ (h.fromEdgeSet_le hadjF)

lemma isStableRootedTreeAt_iff_eq_empty_of_forall_not_adj {G : SimpleGraph V} {v : V}
    (hv : ∀ w, ¬ G.Adj v w) {F : Set (Sym2 V)} : IsStableRootedTreeAt G v F ↔ F = ∅ :=
  ⟨fun h ↦ (isRootedTreeAt_iff_eq_empty_of_forall_not_adj hv).mp h.isRootedTreeAt,
    fun h ↦ h ▸ isStableRootedTreeAt_empty G v⟩

private lemma finsum_pow_ncard_eq_one_of_eq_empty {P : Set (Sym2 V) → Prop}
    (hP : ∀ F, P F ↔ F = ∅) (x : ℝ) :
    (∑ᶠ F : {F : Set (Sym2 V) // P F}, x ^ (F : Set (Sym2 V)).ncard) = 1 := by
  let _ : Unique {F : Set (Sym2 V) // P F} :=
    { default := ⟨∅, (hP ∅).mpr rfl⟩, uniq := fun F ↦ Subtype.ext ((hP F.1).mp F.2) }
  rw [finsum_unique]; change x ^ (∅ : Set (Sym2 V)).ncard = 1; simp

/-- At an isolated vertex `v`, the rooted tree generating function is identically `1`. -/
theorem rootedTreeGenFun_eq_one_of_forall_not_adj {G : SimpleGraph V} {v : V}
    (hv : ∀ w, ¬ G.Adj v w) (x : ℝ) : rootedTreeGenFun G v x = 1 :=
  finsum_pow_ncard_eq_one_of_eq_empty (fun _ ↦ isRootedTreeAt_iff_eq_empty_of_forall_not_adj hv) x
/-- At an isolated vertex `v`, the stable rooted tree generating function is identically `1`. -/
theorem stableRootedTreeGenFun_eq_one_of_forall_not_adj {G : SimpleGraph V} {v : V}
    (hv : ∀ w, ¬ G.Adj v w) (x : ℝ) : stableRootedTreeGenFun G v x = 1 :=
  finsum_pow_ncard_eq_one_of_eq_empty
    (fun _ ↦ isStableRootedTreeAt_iff_eq_empty_of_forall_not_adj hv) x
/-- At an isolated vertex `v`, the `k`-large rooted tree generating function vanishes
for `1 ≤ k`. -/
theorem largeRootedTreeGenFun_eq_zero_of_forall_not_adj {G : SimpleGraph V} {v : V}
    (hv : ∀ w, ¬ G.Adj v w) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    largeRootedTreeGenFun G v k x = 0 := by
  rw [largeRootedTreeGenFun_def]
  have hempty : IsEmpty {F : Set (Sym2 V) // IsLargeRootedTreeAt G v k F} :=
    ⟨fun F ↦ not_isLargeRootedTreeAt_empty_of_pos G v hk
      (((isRootedTreeAt_iff_eq_empty_of_forall_not_adj hv).mp F.2.isRootedTreeAt) ▸ F.2)⟩
  exact @finsum_of_isEmpty _ _ _ hempty _

private lemma ncard_eq_sum_rootedForestComp [Finite V] {G : SimpleGraph V} {S : Finset V}
    {F : Set (Sym2 V)} (h : IsRootedForestOn G (S : Set V) F) :
    F.ncard = ∑ s ∈ S, (rootedForestComp s F).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hunion : S.biUnion (fun s ↦ (rootedForestComp s F).toFinset) = F.toFinset := by
    ext e; simp only [Finset.mem_biUnion, Set.mem_toFinset]
    change (∃ a ∈ (S : Set V), e ∈ rootedForestComp a F) ↔ e ∈ F
    conv_rhs => rw [← biUnion_rootedForestComp h]
    simp only [Set.mem_iUnion, exists_prop]
  have hdisj : (S : Set V).PairwiseDisjoint (fun s ↦ (rootedForestComp s F).toFinset) := by
    intro u₁ hu₁ u₂ hu₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro e he₁ he₂; exact Set.disjoint_left.mp (pairwiseDisjoint_rootedForestComp h hu₁ hu₂ hne)
      (Set.mem_toFinset.mp he₁) (Set.mem_toFinset.mp he₂)
  rw [Set.ncard_eq_toFinset_card', ← hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun s _ ↦ (Set.ncard_eq_toFinset_card' _).symm

private lemma finsum_forest_le_prod_tree [Finite V] {G : SimpleGraph V} (S : Finset V)
    {PF : Set (Sym2 V) → Prop} {PT : V → Set (Sym2 V) → Prop}
    (hF : ∀ F, PF F → IsRootedForestOn G (S : Set V) F)
    (hcomp : ∀ F, PF F → ∀ s ∈ S, PT s (rootedForestComp s F)) {x : ℝ} (hx : 0 ≤ x) :
    (∑ᶠ F : {F : Set (Sym2 V) // PF F}, x ^ (F : Set (Sym2 V)).ncard) ≤
      ∏ s ∈ S, ∑ᶠ T : {T : Set (Sym2 V) // PT s T}, x ^ (T : Set (Sym2 V)).ncard := by
  classical
  let _ : Fintype {F : Set (Sym2 V) // PF F} := Fintype.ofFinite _
  let TreeAt (s : V) := {T : Set (Sym2 V) // PT s T}
  let _ (s : V) : Fintype (TreeAt s) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hprod : (∏ s ∈ S, ∑ᶠ T : TreeAt s, x ^ (T : Set (Sym2 V)).ncard) =
      ∑ g : (s : S) → TreeAt s.1, ∏ s : S, x ^ ((g s) : Set (Sym2 V)).ncard := by
    rw [← Finset.prod_coe_sort S (fun s ↦ ∑ᶠ T : TreeAt s, x ^ (T : Set (Sym2 V)).ncard)]
    simp_rw [finsum_eq_sum_of_fintype]
    exact Fintype.prod_sum fun (s : S) (T : TreeAt s.1) ↦ x ^ (T : Set (Sym2 V)).ncard
  rw [hprod]
  let toTuple : {F : Set (Sym2 V) // PF F} → ((s : S) → TreeAt s.1) :=
    fun F s ↦ ⟨rootedForestComp s.1 F.1, hcomp F.1 F.2 s.1 s.2⟩
  have hinj : Function.Injective toTuple := fun F₁ F₂ h ↦ by
    ext1
    rw [← biUnion_rootedForestComp (hF F₁.1 F₁.2), ← biUnion_rootedForestComp (hF F₂.1 F₂.2)]
    exact Set.iUnion₂_congr fun u hu ↦ congrArg Subtype.val (congrFun h ⟨u, hu⟩)
  let emb : {F : Set (Sym2 V) // PF F} ↪ ((s : S) → TreeAt s.1) := ⟨toTuple, hinj⟩
  let termFn : ((s : S) → TreeAt s.1) → ℝ := fun g ↦ ∏ s : S, x ^ ((g s) : Set (Sym2 V)).ncard
  have hterm : ∀ F : {F : Set (Sym2 V) // PF F},
      x ^ (F : Set (Sym2 V)).ncard = termFn (emb F) := by
    intro F; change x ^ F.1.ncard = ∏ s : S, x ^ (rootedForestComp s.1 F.1).ncard
    rw [Finset.prod_pow_eq_pow_sum,
      Finset.sum_coe_sort S (fun s ↦ (rootedForestComp s F.1).ncard),
      ← ncard_eq_sum_rootedForestComp (hF F.1 F.2)]
  calc ∑ F : {F : Set (Sym2 V) // PF F}, x ^ (F : Set (Sym2 V)).ncard
      = ∑ F : {F : Set (Sym2 V) // PF F}, termFn (emb F) :=
          Finset.sum_congr rfl fun F _ ↦ hterm F
    _ = ∑ g ∈ Finset.univ.map emb, termFn g := (Finset.sum_map Finset.univ emb termFn).symm
    _ ≤ ∑ g : (s : S) → TreeAt s.1, termFn g :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ pow_nonneg hx _

/-- Decomposing each rooted forest on `S` into its `|S|` rooted tree components bounds the forest
generating sum by $\prod_{s \in S} T_{G, s}(x)$ for `0 ≤ x`. -/
theorem finsum_isRootedForestOn_le_prod_rootedTreeGenFun [Finite V] (G : SimpleGraph V)
    (S : Finset V) {x : ℝ} (hx : 0 ≤ x) :
    (∑ᶠ F : {F : Set (Sym2 V) // IsRootedForestOn G (S : Set V) F},
        x ^ (F : Set (Sym2 V)).ncard) ≤ ∏ s ∈ S, rootedTreeGenFun G s x :=
  finsum_forest_le_prod_tree S (fun _ h ↦ h) (fun _ h s _ ↦ isRootedTreeAt_comp h s) hx

/-- Decomposing each stable rooted forest on `S` into its `|S|` stable rooted tree components
bounds the stable forest generating sum by $\prod_{s \in S} S_{G, s}(x)$ for `0 ≤ x`. -/
theorem finsum_isStableRootedForestOn_le_prod_stableRootedTreeGenFun [Finite V] (G : SimpleGraph V)
    (S : Finset V) {x : ℝ} (hx : 0 ≤ x) :
    (∑ᶠ F : {F : Set (Sym2 V) // IsStableRootedForestOn G (S : Set V) F},
        x ^ (F : Set (Sym2 V)).ncard) ≤ ∏ s ∈ S, stableRootedTreeGenFun G s x :=
  finsum_forest_le_prod_tree S (fun _ h ↦ h.1) (fun _ h _ hs ↦ isStableRootedTreeAt_comp h hs) hx

end GeneratingFunctions

/-! ### 4. Claw-Free Permanence and Mantel Neighborhood Bound -/

section ClawFreeAndMantel

variable {V : Type*}

/-- Every induced subgraph of a claw-free graph is claw-free. -/
theorem isClawFree_induce {G : SimpleGraph V} (hcf : G.IsClawFree) (S : Set V) :
    (G.induce S).IsClawFree := by
  rw [isClawFree_iff] at hcf ⊢; intro v t ht hnt
  let t' : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
  refine hcf v.1 t' (fun x hx ↦ ?_) ⟨fun x hx y hy hxy hadj ↦ ?_, by simpa [t'] using hnt.2⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; exact ht hy
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hnt.1 ha hb (Subtype.coe_ne_coe.mp hxy) hadj

/-- In a claw-free graph `G`, every finite independent subset of `G.neighborSet v` has cardinality
at most `2`. -/
theorem card_le_two_of_subset_neighborSet_of_isIndepSet {G : SimpleGraph V}
    (hcf : G.IsClawFree) {v : V} {U : Finset V} (hU : (U : Set V) ⊆ G.neighborSet v)
    (hind : G.IsIndepSet (U : Set V)) : U.card ≤ 2 := by
  by_contra! hlt; obtain ⟨t, htU, hcard⟩ := Finset.exists_subset_card_eq hlt
  have htSub : (t : Set V) ⊆ (U : Set V) := Finset.coe_subset.mpr htU
  exact (isClawFree_iff _).mp hcf v t (htSub.trans hU) ⟨hind.mono htSub, hcard⟩

/-- `Set.ncard` form of `card_le_two_of_subset_neighborSet_of_isIndepSet`. -/
theorem ncard_le_two_of_subset_neighborSet_of_isIndepSet [Finite V] {G : SimpleGraph V}
    (hcf : G.IsClawFree) {v : V} {U : Set V} (hU : U ⊆ G.neighborSet v) (hind : G.IsIndepSet U) :
    U.ncard ≤ 2 := by
  rw [Set.ncard_eq_toFinset_card U (Set.toFinite U)]
  exact card_le_two_of_subset_neighborSet_of_isIndepSet hcf
    (by simpa using hU) (by simpa using hind)

/-- **Mantel's theorem** (`4 * |E(G)| ≤ |V|^2` form). -/
theorem four_mul_card_edgeFinset_le_sq_of_cliqueFree_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) : 4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 :=
  (Nat.mul_le_mul_left 4 ((hG.card_edgeFinset_le (r := 2)).trans_eq turanNumber_two)).trans
    (Nat.mul_div_le _ 4)

private lemma cliqueFree_three_compl_induce_neighborSet {G : SimpleGraph V}
    (hcf : G.IsClawFree) (v : V) : ((G.induce (G.neighborSet v))ᶜ).CliqueFree 3 := by
  intro t ht; let t' : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
  refine (isClawFree_iff _).mp hcf v t' (fun x hx ↦ ?_)
    ⟨fun x hx y hy hxy hadj ↦ ?_, by simpa [t'] using ht.2⟩
  · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact (ht.1 ha hb (Subtype.coe_ne_coe.mp hxy)).2 hadj

/-- In a claw-free graph `G`, any `Finset` family `𝒜` of `2`-element independent subsets of
`G.neighborSet v` satisfies `4 * 𝒜.card ≤ G.degree v ^ 2`. -/
theorem four_mul_card_le_sq_of_forall_indepSet_two_neighborSet [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.IsClawFree) {v : V} {𝒜 : Finset (Finset V)}
    (h𝒜 : ∀ U ∈ 𝒜, (U : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (U : Set V) ∧ U.card = 2) :
    4 * 𝒜.card ≤ G.degree v ^ 2 := by
  classical
  let H : SimpleGraph (G.neighborSet v) := (G.induce (G.neighborSet v))ᶜ
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hmantel : 4 * H.edgeFinset.card ≤ G.degree v ^ 2 := by
    simpa [G.card_neighborSet_eq_degree v] using
      four_mul_card_edgeFinset_le_sq_of_cliqueFree_three
        (cliqueFree_three_compl_induce_neighborSet hcf v)
  have hle : 𝒜.card ≤ H.edgeFinset.card := by
    have hex : ∀ U : 𝒜, ∃ e : H.edgeSet,
        (U.1 : Set V) = {x : V | ∃ u : G.neighborSet v, u ∈ e.1 ∧ u.1 = x} := by
      rintro ⟨U, hUmem⟩; obtain ⟨hUsub, hUind, hUcard⟩ := h𝒜 U hUmem
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hUcard
      have ha : a ∈ G.neighborSet v := hUsub (by simp)
      have hb : b ∈ G.neighborSet v := hUsub (by simp)
      refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), H.mem_edgeSet.mpr
        ⟨Subtype.coe_ne_coe.mp hab, hUind (by simp) (by simp) hab⟩⟩, ?_⟩
      ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.mem_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨⟨a, ha⟩, Or.inl rfl, hx.symm⟩)
        (fun hx ↦ ⟨⟨b, hb⟩, Or.inr rfl, hx.symm⟩),
        fun ⟨u, hu, hux⟩ ↦ hu.elim (fun h1 ↦ Or.inl (hux ▸ congrArg Subtype.val h1))
          (fun h2 ↦ Or.inr (hux ▸ congrArg Subtype.val h2))⟩
    choose f hf_eq using hex
    have hcard := Fintype.card_le_of_injective f fun u₁ u₂ hfeq ↦ by
      ext1; apply Finset.coe_injective; rw [hf_eq u₁, hf_eq u₂, hfeq]
    rwa [Fintype.card_coe, ← Set.toFinset_card H.edgeSet] at hcard
  exact (Nat.mul_le_mul_left 4 hle).trans hmantel

/-- Real division form of `four_mul_card_le_sq_of_forall_indepSet_two_neighborSet`. -/
theorem card_le_quarter_sq_of_forall_indepSet_two_neighborSet [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.IsClawFree) {v : V} {𝒜 : Finset (Finset V)}
    (h𝒜 : ∀ U ∈ 𝒜, (U : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (U : Set V) ∧ U.card = 2) :
    (𝒜.card : ℝ) ≤ (G.degree v : ℝ) ^ 2 / 4 := by
  have h : (4 : ℝ) * (𝒜.card : ℝ) ≤ (G.degree v : ℝ) ^ 2 := by
    exact_mod_cast four_mul_card_le_sq_of_forall_indepSet_two_neighborSet hcf h𝒜
  linarith

/-- In a claw-free graph `G`, the number of `2`-element independent subsets of `G.neighborSet v`
satisfies `4 * count ≤ G.degree v ^ 2`. -/
theorem four_mul_ncard_indepSet_two_neighborSet_le_sq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.IsClawFree) (v : V) :
    4 * {U : Set V | U ⊆ G.neighborSet v ∧ G.IsIndepSet U ∧ U.ncard = 2}.ncard ≤
      G.degree v ^ 2 := by
  classical
  let S := {U : Set V | U ⊆ G.neighborSet v ∧ G.IsIndepSet U ∧ U.ncard = 2}
  have hSfin : S.Finite := Set.toFinite S; rw [Set.ncard_eq_toFinset_card S hSfin]
  let 𝒜 : Finset (Finset V) := hSfin.toFinset.image fun U ↦ U.toFinset
  have hcard : hSfin.toFinset.card = 𝒜.card :=
    (Finset.card_image_of_injOn fun _ _ _ _ heq ↦ Set.toFinset_inj.mp heq).symm
  rw [hcard]; refine four_mul_card_le_sq_of_forall_indepSet_two_neighborSet hcf fun U hU ↦ ?_
  obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨hsub, hind, _⟩ := hSfin.mem_toFinset.mp hU₀
  refine ⟨by simpa using hsub, by simpa using hind, ?_⟩; rwa [← Set.ncard_eq_toFinset_card' U₀]

/-- Real division form of `four_mul_ncard_indepSet_two_neighborSet_le_sq`. -/
theorem ncard_indepSet_two_neighborSet_le_quarter_sq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.IsClawFree) (v : V) :
    ({U : Set V | U ⊆ G.neighborSet v ∧ G.IsIndepSet U ∧ U.ncard = 2}.ncard : ℝ) ≤
      (G.degree v : ℝ) ^ 2 / 4 := by
  have h : (4 : ℝ) *
      ({U : Set V | U ⊆ G.neighborSet v ∧ G.IsIndepSet U ∧ U.ncard = 2}.ncard : ℝ) ≤
      (G.degree v : ℝ) ^ 2 := by
    exact_mod_cast four_mul_ncard_indepSet_two_neighborSet_le_sq hcf v
  linarith

end ClawFreeAndMantel

end Papers.arxiv_2505_04366
