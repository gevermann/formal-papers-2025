module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07503.ActualLabelling

/-!
# Branch Subtrees, Half-Tree Gluing, and Path Suffix Cancellation on Unfolding Trees

First half of Section 3A (`main.tex` lines 559–601) of
Roman Gorazd's *Cocompact unfolding trees* (`arXiv:2507.07503`) under standard Lean axioms:

1. Branch subtrees and forward-cone preservation: `UnfoldingTreeReroot`,
   `unfoldingTreeRerootRoot`, `unfoldingAppend`, `unfoldingAppendEquivPrefix`,
   `pathSplitLast`.
2. Half-tree gluing and automorphism transfer: `RootedSubgraphIso`, `glueIndexedHalfTrees`,
   `unfoldingAutOfRerootIso`, `rerootIsoOfUnfoldingAut`, `halfTree_cons_eq_prefix`,
   `halfTreeSetoid`, `HalfTreeQuot`, `autNeighborEquiv`, `glueConsHalfTrees`,
   `exists_reroot_iso_fixing_subtree`.
3. Right-cancellation and loop squares: `reroot_iso_of_cons`, `reroot_iso_of_comp_right`,
   `reroot_iso_of_loop_sq`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2507_07503
universe u u' u'' v v'

/-! ### 1. Branch Subtrees, Half-Tree Gluing, and Forward-Cone Preservation -/

section BranchSubtrees
variable {V : Type u} [Quiver.{v} V] {R : V}
/-- Re-rooting of the unfolding tree `Quiver.UnfoldingVertex R` at an unfolding vertex `p`. -/
noncomputable abbrev UnfoldingTreeReroot (p : Quiver.UnfoldingVertex R) : Type (max u v) :=
  TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p
/-- Distinguished root vertex `p` inside `UnfoldingTreeReroot p`. -/
noncomputable abbrev unfoldingTreeRerootRoot (p : Quiver.UnfoldingVertex R) :
    UnfoldingTreeReroot p := treeRerootVertex (isDirectedTree_unfoldingVertex R) p p
/-- Concatenation of `p : Quiver.UnfoldingVertex R` with `r : Quiver.UnfoldingVertex p.target`. -/
@[expose] def unfoldingAppend (p : Quiver.UnfoldingVertex R) (r : Quiver.UnfoldingVertex p.target) :
    Quiver.UnfoldingVertex R := ⟨r.target, p.path.comp r.path⟩
/-- Definitional unfolding of `unfoldingAppend`. -/
lemma unfoldingAppend_def (p : Quiver.UnfoldingVertex R) (r : Quiver.UnfoldingVertex p.target) :
    unfoldingAppend p r = ⟨r.target, p.path.comp r.path⟩ := rfl
/-- Target endpoint of `unfoldingAppend p r`. -/
@[simp, grind =] theorem unfoldingAppend_target (p : Quiver.UnfoldingVertex R)
    (r : Quiver.UnfoldingVertex p.target) : (unfoldingAppend p r).target = r.target := rfl
/-- Underlying path of `unfoldingAppend p r`. -/
@[simp, grind =] theorem unfoldingAppend_path (p : Quiver.UnfoldingVertex R)
    (r : Quiver.UnfoldingVertex p.target) : (unfoldingAppend p r).path = p.path.comp r.path := rfl
/-- Appending `Quiver.unfoldingRoot p.target` leaves `p` unchanged. -/
@[simp] theorem unfoldingAppend_root (p : Quiver.UnfoldingVertex R) :
    unfoldingAppend p (Quiver.unfoldingRoot p.target) = p :=
  Quiver.UnfoldingVertex.ext rfl (heq_of_eq (Quiver.Path.comp_nil p.path))
/-- Appending a single-edge extension extends `(unfoldingAppend p r).path` by `e`. -/
@[simp] theorem unfoldingAppend_cons (p : Quiver.UnfoldingVertex R)
    (r : Quiver.UnfoldingVertex p.target) {w : V} (e : r.target ⟶ w) :
    unfoldingAppend p ⟨w, r.path.cons e⟩ = ⟨w, (unfoldingAppend p r).path.cons e⟩ :=
  Quiver.UnfoldingVertex.ext rfl (heq_of_eq (Quiver.Path.comp_cons p.path r.path e))
/-- Appending a single-edge path from `p.target` equals `⟨w, p.path.cons e⟩`. -/
@[simp] theorem unfoldingAppend_nil_cons (p : Quiver.UnfoldingVertex R)
    {w : V} (e : p.target ⟶ w) :
    unfoldingAppend p ⟨w, Quiver.Path.nil.cons e⟩ = ⟨w, p.path.cons e⟩ := rfl
/-- Associativity of `unfoldingAppend`. -/
theorem unfoldingAppend_assoc (p : Quiver.UnfoldingVertex R) (q : Quiver.UnfoldingVertex p.target)
    (r : Quiver.UnfoldingVertex q.target) :
    unfoldingAppend (unfoldingAppend p q) r = unfoldingAppend p (unfoldingAppend q r) :=
  Quiver.UnfoldingVertex.ext rfl (heq_of_eq (Quiver.Path.comp_assoc p.path q.path r.path))
/-- Injectivity of `unfoldingAppend p` in its second argument. -/
theorem unfoldingAppend_injective (p : Quiver.UnfoldingVertex R) :
    Function.Injective (unfoldingAppend p) := by
  rintro ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ h; cases congrArg Quiver.UnfoldingVertex.target h
  exact congrArg (Quiver.UnfoldingVertex.mk t₁) (Quiver.Path.comp_inj_right.mp
    (eq_of_heq ((Quiver.UnfoldingVertex.mk.injEq _ _ _ _).mp h).2))
/-- The image of `unfoldingAppend p` is the forward cone `{ q | UnfoldingPrefix p q }`. -/
theorem mem_range_unfoldingAppend_iff {p q : Quiver.UnfoldingVertex R} :
    q ∈ Set.range (unfoldingAppend p) ↔ UnfoldingPrefix p q :=
  ⟨fun ⟨r, hr⟩ ↦ hr ▸ ⟨r.path, rfl⟩,
    fun ⟨r, hr⟩ ↦ ⟨⟨q.target, r⟩, Quiver.UnfoldingVertex.ext rfl (heq_of_eq hr.symm)⟩⟩
/-- Equivalence between `Quiver.UnfoldingVertex p.target` and `{ q // UnfoldingPrefix p q }`. -/
@[expose] noncomputable def unfoldingAppendEquivPrefix (p : Quiver.UnfoldingVertex R) :
    Quiver.UnfoldingVertex p.target ≃ { q : Quiver.UnfoldingVertex R // UnfoldingPrefix p q } :=
  (Equiv.ofInjective (unfoldingAppend p) (unfoldingAppend_injective p)).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_range_unfoldingAppend_iff)
@[simp] theorem unfoldingAppendEquivPrefix_apply_coe (p : Quiver.UnfoldingVertex R)
    (r : Quiver.UnfoldingVertex p.target) :
    (unfoldingAppendEquivPrefix p r).1 = unfoldingAppend p r := by rfl
private def pathSplitFirst {u z : V} (r : Quiver.Path u z) (hr : 0 < r.length) :
    Σ s : Quiver.Star u,
      { r' : Quiver.Path s.1 z // r = (Quiver.Path.nil.cons s.2).comp r' } := by
  induction r with
  | nil => exact (Nat.lt_irrefl 0 hr).elim
  | @cons _ c r₀ e ih =>
    by_cases h0 : r₀.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero r₀ h0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero r₀ h0; exact ⟨⟨c, e⟩, ⟨.nil, rfl⟩⟩
    · obtain ⟨s, ⟨r', hr'⟩⟩ := ih (Nat.pos_of_ne_zero h0)
      exact ⟨s, ⟨r'.cons e, by rw [Quiver.Path.comp_cons, ← hr']⟩⟩
/-- Split a non-trivial path `p : Quiver.Path R x` with `x ≠ R` at its final arrow. -/
def pathSplitLast : ∀ {x : V} (p : Quiver.Path R x), x ≠ R →
    Σ p₀ : Quiver.UnfoldingVertex R, { e : p₀.target ⟶ x // p = p₀.path.cons e }
  | _, .nil, hx => (hx rfl).elim
  | _, @Quiver.Path.cons _ _ _ u _ p₀ e, _ => ⟨⟨u, p₀⟩, ⟨e, rfl⟩⟩
end BranchSubtrees

section TreeHalfTreeGluing
/-- Rooted induced-subgraph isomorphism between vertex subsets `S₁ ⊆ V(G₁)` and `S₂ ⊆ V(G₂)`. -/
structure RootedSubgraphIso {α : Type u} {β : Type u'}
    (G₁ : SimpleGraph α) (S₁ : Set α) (r₁ : α) (G₂ : SimpleGraph β) (S₂ : Set β) (r₂ : β) where
  /-- Underlying bijection between vertex subsets `S₁` and `S₂`. -/
  toEquiv : S₁ ≃ S₂
  /-- Adjacency preservation across `toEquiv`. -/
  map_adj : ∀ {x y : S₁}, G₂.Adj (toEquiv x).1 (toEquiv y).1 ↔ G₁.Adj x.1 y.1
  /-- Root preservation whenever `r₁ ∈ S₁`. -/
  map_root : ∀ hr₁ : r₁ ∈ S₁, (toEquiv ⟨r₁, hr₁⟩).1 = r₂
/-- Inverse of a `RootedSubgraphIso` when `r₂ ∈ S₂ → r₁ ∈ S₁`. -/
def RootedSubgraphIso.symm {α : Type u} {β : Type u'}
    {G₁ : SimpleGraph α} {S₁ : Set α} {r₁ : α} {G₂ : SimpleGraph β} {S₂ : Set β} {r₂ : β}
    (hr₂ : r₂ ∈ S₂ → r₁ ∈ S₁) (e : RootedSubgraphIso G₁ S₁ r₁ G₂ S₂ r₂) :
    RootedSubgraphIso G₂ S₂ r₂ G₁ S₁ r₁ :=
  ⟨e.toEquiv.symm, fun {x y} ↦
    (e.map_adj (x := e.toEquiv.symm x) (y := e.toEquiv.symm y)).symm.trans
      (by rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]),
   fun h₂ ↦ congrArg Subtype.val ((congrArg e.toEquiv.symm
    (Subtype.ext (e.map_root (hr₂ h₂)))).symm.trans (e.toEquiv.symm_apply_apply ⟨r₁, hr₂ h₂⟩))⟩
/-- Composition of two `RootedSubgraphIso` equivalences. -/
def RootedSubgraphIso.trans {α : Type u} {β : Type u'} {γ : Type u''}
    {G₁ : SimpleGraph α} {S₁ : Set α} {r₁ : α} {G₂ : SimpleGraph β} {S₂ : Set β} {r₂ : β}
    {G₃ : SimpleGraph γ} {S₃ : Set γ} {r₃ : γ}
    (e₁ : RootedSubgraphIso G₁ S₁ r₁ G₂ S₂ r₂) (e₂ : RootedSubgraphIso G₂ S₂ r₂ G₃ S₃ r₃) :
    RootedSubgraphIso G₁ S₁ r₁ G₃ S₃ r₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.map_adj.trans e₁.map_adj, fun hr₁ ↦ by
    have heq : e₁.toEquiv ⟨r₁, hr₁⟩ = ⟨r₂, e₁.map_root hr₁ ▸ (e₁.toEquiv ⟨r₁, hr₁⟩).2⟩ :=
      Subtype.ext (e₁.map_root hr₁)
    change (e₂.toEquiv (e₁.toEquiv ⟨r₁, hr₁⟩)).1 = r₃; rw [heq]; exact e₂.map_root _⟩
/-- Induced `RootedSubgraphIso` on half-trees from a global graph isomorphism `g : T₁ ≃g T₂`. -/
def rootedSubgraphIsoOfGraphIsoHalfTree {α : Type u} {β : Type u'}
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (g : T₁ ≃g T₂) (u v : α) :
    RootedSubgraphIso T₁ (SimpleGraph.orientedHalfTree T₁ u v) v
      T₂ (SimpleGraph.orientedHalfTree T₂ (g u) (g v)) (g v) :=
  ⟨⟨fun x ↦ ⟨g x.1, (g.mem_orientedHalfTree_iff u v x.1).mpr x.2⟩,
    fun y ↦ ⟨g.symm y.1, by
      have h := (g.mem_orientedHalfTree_iff u v (g.symm y.1)).mp
      rw [g.apply_symm_apply] at h; exact h y.2⟩,
    fun x ↦ Subtype.ext (g.left_inv x.1), fun y ↦ Subtype.ext (g.right_inv y.1)⟩,
   g.map_adj_iff, fun _ ↦ rfl⟩
private def walkDeleteEdgeOfNotMemSupport {α : Type u} {G : SimpleGraph α} (u v : α) :
    ∀ {a b : α} (w : G.Walk a b), u ∉ w.support → (G.deleteEdges {s(u, v)}).Walk a b
  | _, _, .nil, _ => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ hac w', hnot => by
    have hnot' : u ∉ w'.support := fun hm ↦ hnot (by simp [hm])
    refine .cons (SimpleGraph.deleteEdges_adj.mpr ⟨hac, fun hm ↦ ?_⟩)
      (walkDeleteEdgeOfNotMemSupport u v w' hnot')
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨rfl, _⟩ | ⟨_, rfl⟩
    exacts [hnot (by simp), hnot' (SimpleGraph.Walk.start_mem_support w')]
private lemma halfTree_disjoint_of_ne_neighbor {α : Type u} {T : SimpleGraph α}
    (hT : T.IsTree) {p : α} {y₁ y₂ : T.neighborSet p} (hne : y₁ ≠ y₂) :
    Disjoint (SimpleGraph.orientedHalfTree T p y₁.1) (SimpleGraph.orientedHalfTree T p y₂.1) :=
  Disjoint.mono_right (SimpleGraph.orientedHalfTree_mono_step hT y₁.2.symm y₂.2 fun h ↦
    hne (Subtype.ext h.symm)) (SimpleGraph.orientedHalfTree_disjoint_symm hT y₁.2)
private lemma exists_mem_halfTree_neighbor_of_ne {α : Type u} {T : SimpleGraph α}
    (hT : T.IsTree) {p x : α} (hx : x ≠ p) :
    ∃ y : T.neighborSet p, x ∈ SimpleGraph.orientedHalfTree T p y.1 := by
  obtain ⟨_ | @⟨_, y, _, hpy, w'⟩, hw, _⟩ := hT.existsUnique_path p x
  · exact (hx rfl).elim
  · rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    exact ⟨⟨y, hpy⟩, (SimpleGraph.mem_orientedHalfTree_iff _ _ _ _).mpr
      ⟨walkDeleteEdgeOfNotMemSupport p y w' hw.2⟩⟩
private noncomputable def branchIndexedEquiv {α : Type u} {ι : Type*} {T : SimpleGraph α}
    (hT : T.IsTree) (p : α) (e : ι ≃ T.neighborSet p) :
    α ≃ Unit ⊕ Σ i : ι, SimpleGraph.orientedHalfTree T p (e i).1 := by
  classical exact
    { toFun := fun x ↦ if hx : x = p then .inl () else
        let h := exists_mem_halfTree_neighbor_of_ne hT hx
        .inr ⟨e.symm h.choose, ⟨x, by rw [e.apply_symm_apply]; exact h.choose_spec⟩⟩
      invFun := fun | .inl _ => p | .inr ⟨_, z⟩ => z.1
      left_inv := fun x ↦ by dsimp only; split_ifs with hx; exacts [hx.symm, rfl]
      right_inv := fun
        | .inl () => by simp
        | .inr ⟨i, ⟨x, hx⟩⟩ => by
          dsimp only; split_ifs with h
          · exact (SimpleGraph.fst_notMem_orientedHalfTree hT (e i).2 (h ▸ hx)).elim
          · have hyy : (exists_mem_halfTree_neighbor_of_ne hT h).choose = e i :=
              not_not.mp fun hne ↦ Set.disjoint_left.mp (halfTree_disjoint_of_ne_neighbor hT hne)
                (exists_mem_halfTree_neighbor_of_ne hT h).choose_spec hx
            have hi : e.symm (exists_mem_halfTree_neighbor_of_ne hT h).choose = i := by
              rw [hyy]; exact e.symm_apply_apply i
            congr 1; exact Sigma.ext hi (by subst hi; rfl) }
private lemma branchIndexedEquiv_adj_iff {α : Type u} {ι : Type*} {T : SimpleGraph α}
    (hT : T.IsTree) (p : α) (e : ι ≃ T.neighborSet p)
    (u v : Unit ⊕ Σ i : ι, SimpleGraph.orientedHalfTree T p (e i).1) :
    T.Adj ((branchIndexedEquiv hT p e).symm u) ((branchIndexedEquiv hT p e).symm v) ↔
      match u, v with
      | .inl _, .inl _ => False | .inl _, .inr ⟨i, z⟩ => z.1 = (e i).1
      | .inr ⟨i, z⟩, .inl _ => z.1 = (e i).1
      | .inr ⟨i₁, z₁⟩, .inr ⟨i₂, z₂⟩ => i₁ = i₂ ∧ T.Adj z₁.1 z₂.1 := by
  have hctr (i : ι) (z : SimpleGraph.orientedHalfTree T p (e i).1) : T.Adj p z.1 ↔ z.1 = (e i).1 :=
    ⟨fun hadj ↦ not_not.mp fun hne ↦ Set.disjoint_left.mp (halfTree_disjoint_of_ne_neighbor hT
        (y₁ := ⟨z.1, hadj⟩) (y₂ := e i) fun h ↦ hne (congrArg Subtype.val h))
        (SimpleGraph.self_mem_orientedHalfTree T p z.1) z.2, fun h ↦ by rw [h]; exact (e i).2⟩
  rcases u with ⟨⟩ | ⟨i₁, z₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, z₂⟩
  · change T.Adj p p ↔ False; simp
  · exact hctr i₂ z₂
  · exact (T.adj_comm _ _).trans (hctr i₁ z₁)
  · refine ⟨fun hadj ↦ ⟨?_, hadj⟩, fun h ↦ h.2⟩; by_contra hne
    have hnp (j : ι) (z : SimpleGraph.orientedHalfTree T p (e j).1) : z.1 ≠ p := fun h ↦ by
      have hz := z.2; rw [h] at hz; exact SimpleGraph.fst_notMem_orientedHalfTree hT (e j).2 hz
    have hdel : (T.deleteEdges {s(p, (e i₁).1)}).Adj z₁.1 z₂.1 := SimpleGraph.deleteEdges_adj.mpr
      ⟨hadj, fun hm ↦ by
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h, _⟩ | ⟨_, h⟩
        exacts [hnp i₁ z₁ h, hnp i₂ z₂ h]⟩
    exact Set.disjoint_left.mp (halfTree_disjoint_of_ne_neighbor hT (e.injective.ne hne))
      ((SimpleGraph.mem_orientedHalfTree_iff _ _ _ _).mpr
        ((SimpleGraph.mem_orientedHalfTree_iff _ _ _ _).mp z₁.2 |>.trans hdel.reachable)) z₂.2
/-- Assemble a global tree isomorphism `T₁ ≃g T₂` mapping `p` to `q` from branch isomorphisms. -/
noncomputable def glueIndexedHalfTrees {α : Type u} {β : Type u'} {ι : Type*}
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (p : α) (q : β)
    (e₁ : ι ≃ T₁.neighborSet p) (e₂ : ι ≃ T₂.neighborSet q)
    (φ : ∀ i : ι, RootedSubgraphIso T₁ (SimpleGraph.orientedHalfTree T₁ p (e₁ i).1) (e₁ i).1
      T₂ (SimpleGraph.orientedHalfTree T₂ q (e₂ i).1) (e₂ i).1) : T₁ ≃g T₂ where
  toEquiv := (branchIndexedEquiv hT₁ p e₁).trans
    ((Equiv.sumCongr (Equiv.refl Unit) (Equiv.sigmaCongrRight fun i ↦ (φ i).toEquiv)).trans
      (branchIndexedEquiv hT₂ q e₂).symm)
  map_rel_iff' := fun {x₁ x₂} ↦ by
    have hx₁ := ((branchIndexedEquiv hT₁ p e₁).symm_apply_apply x₁).symm
    have hx₂ := ((branchIndexedEquiv hT₁ p e₁).symm_apply_apply x₂).symm
    have hbr (i : ι) (z : SimpleGraph.orientedHalfTree T₁ p (e₁ i).1) :
        ((φ i).toEquiv z).1 = (e₂ i).1 ↔ z.1 = (e₁ i).1 := by
      have hr := SimpleGraph.self_mem_orientedHalfTree T₁ p (e₁ i).1
      have hroot := (φ i).map_root hr
      refine ⟨fun h ↦ congrArg Subtype.val ((φ i).toEquiv.injective
        (Subtype.ext (h.trans hroot.symm))), fun h ↦ ?_⟩
      rw [show z = ⟨(e₁ i).1, hr⟩ from Subtype.ext h]; exact hroot
    simp only [Equiv.trans_apply]; rw [branchIndexedEquiv_adj_iff hT₂ q e₂]
    conv_rhs => rw [hx₁, hx₂, branchIndexedEquiv_adj_iff hT₁ p e₁]
    rcases branchIndexedEquiv hT₁ p e₁ x₁ with ⟨⟩ | ⟨i₁, z₁⟩ <;>
      rcases branchIndexedEquiv hT₁ p e₁ x₂ with ⟨⟩ | ⟨i₂, z₂⟩
    exacts [Iff.rfl, hbr i₂ z₂, hbr i₁ z₁,
      ⟨fun ⟨hi, hadj⟩ ↦ by subst hi; exact ⟨rfl, (φ i₁).map_adj.mp hadj⟩,
       fun ⟨hi, hadj⟩ ↦ by subst hi; exact ⟨rfl, (φ i₁).map_adj.mpr hadj⟩⟩]
/-- Center evaluation lemma for `glueIndexedHalfTrees`. -/
@[simp] theorem glueIndexedHalfTrees_center {α : Type u} {β : Type u'} {ι : Type*}
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (p : α) (q : β)
    (e₁ : ι ≃ T₁.neighborSet p) (e₂ : ι ≃ T₂.neighborSet q)
    (φ : ∀ i : ι, RootedSubgraphIso T₁ (SimpleGraph.orientedHalfTree T₁ p (e₁ i).1) (e₁ i).1
      T₂ (SimpleGraph.orientedHalfTree T₂ q (e₂ i).1) (e₂ i).1) :
    glueIndexedHalfTrees hT₁ hT₂ p q e₁ e₂ φ p = q := by
  have hp : branchIndexedEquiv hT₁ p e₁ p = Sum.inl () := by simp [branchIndexedEquiv]
  change (branchIndexedEquiv hT₂ q e₂).symm _ = q; rw [hp]; rfl
/-- Branch evaluation lemma for `glueIndexedHalfTrees`. -/
theorem glueIndexedHalfTrees_apply_branch {α : Type u} {β : Type u'} {ι : Type*}
    {T₁ : SimpleGraph α} {T₂ : SimpleGraph β} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (p : α) (q : β)
    (e₁ : ι ≃ T₁.neighborSet p) (e₂ : ι ≃ T₂.neighborSet q)
    (φ : ∀ i : ι, RootedSubgraphIso T₁ (SimpleGraph.orientedHalfTree T₁ p (e₁ i).1) (e₁ i).1
      T₂ (SimpleGraph.orientedHalfTree T₂ q (e₂ i).1) (e₂ i).1)
    (i : ι) {x : α} (hx : x ∈ SimpleGraph.orientedHalfTree T₁ p (e₁ i).1) :
    glueIndexedHalfTrees hT₁ hT₂ p q e₁ e₂ φ x = ((φ i).toEquiv ⟨x, hx⟩).1 := by
  have hbr : branchIndexedEquiv hT₁ p e₁ x = Sum.inr ⟨i, ⟨x, hx⟩⟩ :=
    (branchIndexedEquiv hT₁ p e₁).symm.injective
      (by rw [(branchIndexedEquiv hT₁ p e₁).symm_apply_apply]; rfl)
  change (branchIndexedEquiv hT₂ q e₂).symm _ = _; rw [hbr]; rfl
end TreeHalfTreeGluing

section UnfoldingHalfTrees
variable {V : Type u} [Quiver.{v} V] {R : V}
/-- Convert a rooted re-rooted unfolding isomorphism `φ` into a pointed graph automorphism. -/
@[expose] noncomputable def unfoldingAutOfRerootIso {p q : Quiver.UnfoldingVertex R}
    (φ : Quiver.RootedEquiv (UnfoldingTreeReroot p) (unfoldingTreeRerootRoot p)
      (UnfoldingTreeReroot q) (unfoldingTreeRerootRoot q)) :
    { g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R // g p = q } :=
  let hTU := isDirectedTree_unfoldingVertex R
  let gU := ((simpleGraphIsoOfEq (underlyingGraph_treeReroot _ hTU p).symm).trans
    φ.toEquiv.underlyingGraphIso).trans
    (simpleGraphIsoOfEq (underlyingGraph_treeReroot _ hTU q))
  ⟨((simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R)).trans gU).trans
    (simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R).symm), φ.map_root⟩
/-- Pointwise evaluation of `(unfoldingAutOfRerootIso φ).1`. -/
@[simp] theorem unfoldingAutOfRerootIso_apply {p q : Quiver.UnfoldingVertex R}
    (φ : Quiver.RootedEquiv (UnfoldingTreeReroot p) (unfoldingTreeRerootRoot p)
      (UnfoldingTreeReroot q) (unfoldingTreeRerootRoot q))
    (x : Quiver.UnfoldingVertex R) :
    (unfoldingAutOfRerootIso φ).1 x = φ.objEquiv x := by rfl
/-- Convert a pointed graph automorphism `g` (`g p = q`) into a rooted re-root isomorphism. -/
noncomputable def rerootIsoOfUnfoldingAut {p q : Quiver.UnfoldingVertex R}
    (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R) (hg : g p = q) :
    Quiver.RootedEquiv (UnfoldingTreeReroot p) (unfoldingTreeRerootRoot p)
      (UnfoldingTreeReroot q) (unfoldingTreeRerootRoot q) :=
  let hTU := isDirectedTree_unfoldingVertex R
  let gU := ((simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R).symm).trans g).trans
    (simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R))
  directedTreeEquivOfUnderlyingGraphIso (isDirectedTree_treeReroot hTU p)
    (isDirectedTree_treeReroot hTU q)
    (((simpleGraphIsoOfEq (underlyingGraph_treeReroot _ hTU p)).trans gU).trans
      (simpleGraphIsoOfEq (underlyingGraph_treeReroot _ hTU q).symm)) hg
/-- Adjacency in `Quiver.unfoldingUnderlyingGraph R` along a one-step path extension. -/
lemma unfoldingUnderlyingGraph_adj_cons (p : Quiver.UnfoldingVertex R)
    {w : V} (e : p.target ⟶ w) : (Quiver.unfoldingUnderlyingGraph R).Adj p ⟨w, p.path.cons e⟩ :=
  Quiver.unfoldingUnderlyingGraph_adj.mpr (Or.inl ⟨ULift.up ⟨e, rfl⟩⟩)
/-- The forward half-tree of `(p, p · e)` coincides with `{ x | UnfoldingPrefix (p · e) x }`. -/
lemma halfTree_cons_eq_prefix (p : Quiver.UnfoldingVertex R) {w : V} (e : p.target ⟶ w) :
    SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R) p ⟨w, p.path.cons e⟩ =
      { x : Quiver.UnfoldingVertex R | UnfoldingPrefix ⟨w, p.path.cons e⟩ x } := by
  let T := Quiver.unfoldingUnderlyingGraph R; let c : Quiver.UnfoldingVertex R := ⟨w, p.path.cons e⟩
  ext x; rw [SimpleGraph.mem_orientedHalfTree_iff]; constructor
  · rintro ⟨wk⟩
    have hclosed {a b : Quiver.UnfoldingVertex R} (w₀ : (T.deleteEdges {s(p, c)}).Walk a b)
        (ha : UnfoldingPrefix c a) : UnfoldingPrefix c b := by
      induction w₀ with
      | nil => exact ha
      | @cons a d b had _ ih =>
        apply ih; rw [SimpleGraph.deleteEdges_adj] at had
        rcases Quiver.unfoldingUnderlyingGraph_adj.mp had.1 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · obtain ⟨r, hr⟩ := ha
          exact ⟨r.cons f.down.arrow, by rw [f.down.eq_cons, hr, Quiver.Path.comp_cons]⟩
        · have heqa : (⟨a.target, d.path.cons f.down.arrow⟩ : Quiver.UnfoldingVertex R) = a :=
            Quiver.UnfoldingVertex.ext rfl (heq_of_eq f.down.eq_cons.symm)
          rcases (unfoldingPrefix_cons_iff c d f.down.arrow).mp (by rwa [heqa]) with hcd | hcd
          · exfalso; rcases p with ⟨tp, pp⟩; rcases d with ⟨td, pd⟩; dsimp [c] at hcd
            cases congrArg Quiver.UnfoldingVertex.target hcd
            have hcp : pp.cons e = pd.cons f.down.arrow :=
              eq_of_heq ((Quiver.UnfoldingVertex.mk.injEq _ (pp.cons e) _ _).mp hcd).2
            cases Quiver.Path.obj_eq_of_cons_eq_cons hcp
            have hpd : (⟨tp, pp⟩ : Quiver.UnfoldingVertex R) = ⟨tp, pd⟩ :=
              Quiver.UnfoldingVertex.ext rfl (Quiver.Path.heq_of_cons_eq_cons hcp)
            have hca : c = a := hcd.trans heqa
            exact had.2 (by rw [← hpd, ← hca, Sym2.eq_swap]; rfl)
          · exact hcd
    exact hclosed wk ⟨.nil, (Quiver.Path.comp_nil _).symm⟩
  · rintro ⟨r, hr⟩
    have hreach {z : V} (r : Quiver.Path w z) :
        (T.deleteEdges {s(p, c)}).Reachable c ⟨z, c.path.comp r⟩ := by
      induction r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u t r₀ f ih =>
        refine ih.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨by
          rw [Quiver.Path.comp_cons]; exact unfoldingUnderlyingGraph_adj_cons ⟨u, c.path.comp r₀⟩ f,
          fun hm ↦ ?_⟩))
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨h, _⟩ | ⟨_, h⟩ <;>
          [have hl := congrArg (fun q ↦ q.path.length) h;
           have hl := congrArg (fun q ↦ q.path.length) (Quiver.Path.comp_cons c.path r₀ f ▸ h)] <;>
          [simp [c, Quiver.Path.length_comp] at hl; simp [c, Quiver.Path.length_comp] at hl] <;>
          omega
    rcases x with ⟨tx, px⟩; dsimp at hr
    have hx : (⟨tx, px⟩ : Quiver.UnfoldingVertex R) = ⟨tx, c.path.comp r⟩ :=
      Quiver.UnfoldingVertex.ext rfl (heq_of_eq hr)
    rw [hx]; exact hreach r
private noncomputable def forwardHalfTreeIso {R₁ : V} (p : Quiver.UnfoldingVertex R₁)
    (s : Quiver.Star p.target) :
    RootedSubgraphIso (Quiver.unfoldingUnderlyingGraph s.1) Set.univ (Quiver.unfoldingRoot s.1)
      (Quiver.unfoldingUnderlyingGraph R₁)
      (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R₁) p ⟨s.1, p.path.cons s.2⟩)
      ⟨s.1, p.path.cons s.2⟩ :=
  ⟨(Equiv.Set.univ (Quiver.UnfoldingVertex s.1)).trans
    ((unfoldingAppendEquivPrefix ⟨s.1, p.path.cons s.2⟩).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [halfTree_cons_eq_prefix p s.2]; exact Iff.rfl)),
   fun {x y} ↦ by
    let c : Quiver.UnfoldingVertex R₁ := ⟨s.1, p.path.cons s.2⟩
    change (Quiver.unfoldingUnderlyingGraph R₁).Adj (unfoldingAppend c x.1)
      (unfoldingAppend c y.1) ↔ (Quiver.unfoldingUnderlyingGraph s.1).Adj x.1 y.1
    simp only [Quiver.unfoldingUnderlyingGraph_adj]
    have hhom (a b : Quiver.UnfoldingVertex s.1) :
        Nonempty (unfoldingAppend c a ⟶ unfoldingAppend c b) ↔ Nonempty (a ⟶ b) :=
      ⟨fun ⟨f⟩ ↦ ⟨ULift.up ⟨f.down.arrow, Quiver.Path.comp_inj_right.mp (by
          have h := f.down.eq_cons; dsimp [unfoldingAppend] at h
          rwa [← Quiver.Path.comp_cons] at h)⟩⟩,
        fun ⟨f⟩ ↦ ⟨ULift.up ⟨f.down.arrow, by simp [f.down.eq_cons, Quiver.Path.comp_cons]⟩⟩⟩
    rw [hhom x.1 y.1, hhom y.1 x.1],
   fun _ ↦ unfoldingAppend_root ⟨s.1, p.path.cons s.2⟩⟩
/-- Canonical isomorphism between forward half-trees of two arrows targeting the same vertex. -/
noncomputable def forwardHalfTreeIsoCongr {R₁ R₂ : V}
    (p₁ : Quiver.UnfoldingVertex R₁) (p₂ : Quiver.UnfoldingVertex R₂)
    (s₁ : Quiver.Star p₁.target) (s₂ : Quiver.Star p₂.target) (hs : s₁.1 = s₂.1) :
    RootedSubgraphIso (Quiver.unfoldingUnderlyingGraph R₁)
      (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R₁)
        p₁ ⟨s₁.1, p₁.path.cons s₁.2⟩)
      ⟨s₁.1, p₁.path.cons s₁.2⟩ (Quiver.unfoldingUnderlyingGraph R₂)
      (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R₂)
        p₂ ⟨s₂.1, p₂.path.cons s₂.2⟩)
      ⟨s₂.1, p₂.path.cons s₂.2⟩ := by
  rcases s₁ with ⟨u, e₁⟩; rcases s₂ with ⟨w, e₂⟩; dsimp at hs; cases hs
  exact (RootedSubgraphIso.symm (fun _ ↦ trivial) (forwardHalfTreeIso p₁ ⟨u, e₁⟩)).trans
    (forwardHalfTreeIso p₂ ⟨u, e₂⟩)
/-- Oriented edge in the undirected tree `Quiver.unfoldingUnderlyingGraph R`. -/
abbrev OrientedTreeEdge (R : V) : Type (max u v) :=
  { e : Quiver.UnfoldingVertex R × Quiver.UnfoldingVertex R //
    (Quiver.unfoldingUnderlyingGraph R).Adj e.1 e.2 }
/-- Equivalence relation on oriented edges of `Quiver.unfoldingUnderlyingGraph R` by rooted
isomorphism of their half-trees. -/
@[expose] def halfTreeSetoid (R : V) : Setoid (OrientedTreeEdge R) where
  r e₁ e₂ := Nonempty (RootedSubgraphIso (Quiver.unfoldingUnderlyingGraph R)
    (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R) e₁.1.1 e₁.1.2) e₁.1.2
    (Quiver.unfoldingUnderlyingGraph R)
    (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R) e₂.1.1 e₂.1.2) e₂.1.2)
  iseqv := ⟨fun _ ↦ ⟨⟨Equiv.refl _, Iff.rfl, fun _ ↦ rfl⟩⟩,
    fun ⟨φ⟩ ↦ ⟨φ.symm fun _ ↦ SimpleGraph.self_mem_orientedHalfTree _ _ _⟩,
    fun ⟨φ₁⟩ ⟨φ₂⟩ ↦ ⟨φ₁.trans φ₂⟩⟩
/-- Quotient of oriented edges of `Quiver.unfoldingUnderlyingGraph R` by half-tree isomorphism. -/
abbrev HalfTreeQuot (R : V) : Type (max u v) := Quotient (halfTreeSetoid R)
/-- Forward-oriented edge `(p, p · s)` in `OrientedTreeEdge R`. -/
@[expose] def fwdOrientedEdge (p : Quiver.UnfoldingVertex R) (s : Quiver.Star p.target) :
    OrientedTreeEdge R := ⟨(p, ⟨s.1, p.path.cons s.2⟩), unfoldingUnderlyingGraph_adj_cons p s.2⟩
/-- Backward-oriented edge `(p · e, p)` in `OrientedTreeEdge R`. -/
@[expose] def backOrientedEdge (p : Quiver.UnfoldingVertex R) {w : V} (e : p.target ⟶ w) :
    OrientedTreeEdge R := ⟨(⟨w, p.path.cons e⟩, p), (unfoldingUnderlyingGraph_adj_cons p e).symm⟩
/-- Forward half-trees with equal target vertices determine the same class in `HalfTreeQuot R`. -/
lemma halfTreeQuot_fwd_eq_of_star_eq (p q : Quiver.UnfoldingVertex R)
    (s : Quiver.Star p.target) (t : Quiver.Star q.target) (hst : s.1 = t.1) :
    (Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge p s) : HalfTreeQuot R) =
      Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge q t) :=
  Quotient.sound ⟨forwardHalfTreeIsoCongr p q s t hst⟩
/-- Equal forward half-tree classes characterize rooted equivalence of unfolding trees at `s.1`
and `t.1`. -/
lemma halfTreeQuot_fwd_iff_unfoldingEquiv (p q : Quiver.UnfoldingVertex R)
    (s : Quiver.Star p.target) (t : Quiver.Star q.target) :
    (Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge p s) : HalfTreeQuot R) =
        Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge q t) ↔
      Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex s.1) (Quiver.unfoldingRoot s.1)
        (Quiver.UnfoldingVertex t.1) (Quiver.unfoldingRoot t.1)) := by
  rw [Quotient.eq]; refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · let ψ := (forwardHalfTreeIso p s).trans
      (φ.trans (RootedSubgraphIso.symm (fun _ ↦ trivial) (forwardHalfTreeIso q t)))
    let g : Quiver.unfoldingUnderlyingGraph s.1 ≃g Quiver.unfoldingUnderlyingGraph t.1 :=
      { toEquiv := (Equiv.Set.univ _).symm.trans (ψ.toEquiv.trans (Equiv.Set.univ _))
        map_rel_iff' := fun {x y} ↦ ψ.map_adj (x := ⟨x, trivial⟩) (y := ⟨y, trivial⟩) }
    exact ⟨directedTreeEquivOfUnderlyingGraphIso
      (isDirectedTree_unfoldingVertex s.1) (isDirectedTree_unfoldingVertex t.1)
      (((simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def s.1).symm).trans g).trans
        (simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def t.1))) (ψ.map_root trivial)⟩
  · let g : Quiver.unfoldingUnderlyingGraph s.1 ≃g Quiver.unfoldingUnderlyingGraph t.1 :=
      ((simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def s.1)).trans
        e.toEquiv.underlyingGraphIso).trans
        (simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def t.1).symm)
    exact ⟨(RootedSubgraphIso.symm (fun _ ↦ trivial) (forwardHalfTreeIso p s)).trans
      ((⟨(Equiv.Set.univ _).trans (g.toEquiv.trans (Equiv.Set.univ _).symm),
        g.map_adj_iff, fun _ ↦ e.map_root⟩ : RootedSubgraphIso _ _ _ _ _ _).trans
        (forwardHalfTreeIso q t))⟩
/-- Multiset of half-tree isomorphism classes of edges incident to `p`. -/
noncomputable def neighborHalfTreeMultiset (p : Quiver.UnfoldingVertex R)
    [Fintype ((Quiver.unfoldingUnderlyingGraph R).neighborSet p)] : Multiset (HalfTreeQuot R) :=
  (Finset.univ : Finset ((Quiver.unfoldingUnderlyingGraph R).neighborSet p)).val.map
    fun y ↦ Quotient.mk (halfTreeSetoid R) ⟨(p, y.1), y.2⟩
/-- Bijection on neighbor sets induced by an automorphism `g` sending `p` to `q`. -/
@[expose] noncomputable def autNeighborEquiv
    (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
    {p q : Quiver.UnfoldingVertex R} (hpq : g p = q) :
    (Quiver.unfoldingUnderlyingGraph R).neighborSet p ≃
      (Quiver.unfoldingUnderlyingGraph R).neighborSet q where
  toFun y := ⟨g y.1, hpq ▸ g.map_adj_iff.mpr y.2⟩
  invFun z := ⟨g.symm z.1, by
    have h := g.symm.map_adj_iff.mpr z.2; rwa [g.symm_apply_eq.mpr hpq.symm] at h⟩
  left_inv y := Subtype.ext (g.symm_apply_apply y.1)
  right_inv z := Subtype.ext (g.apply_symm_apply z.1)
/-- Underlying vertex of `autNeighborEquiv`. -/
@[simp] theorem autNeighborEquiv_apply_coe
    (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
    {p q : Quiver.UnfoldingVertex R} (hpq : g p = q)
    (y : (Quiver.unfoldingUnderlyingGraph R).neighborSet p) :
    (autNeighborEquiv g hpq y).1 = g y.1 := by rfl
/-- Automorphisms preserve `neighborHalfTreeMultiset`. -/
theorem neighborHalfTreeMultiset_eq_of_aut
    (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
    (p q : Quiver.UnfoldingVertex R) (hpq : g p = q)
    [Fintype ((Quiver.unfoldingUnderlyingGraph R).neighborSet p)]
    [Fintype ((Quiver.unfoldingUnderlyingGraph R).neighborSet q)] :
    neighborHalfTreeMultiset p = neighborHalfTreeMultiset q := by
  subst hpq
  have huniv : (Finset.univ : Finset ((Quiver.unfoldingUnderlyingGraph R).neighborSet (g p))) =
      (Finset.univ : Finset ((Quiver.unfoldingUnderlyingGraph R).neighborSet p)).map
        (autNeighborEquiv g rfl).toEmbedding := by ext; simp
  dsimp [neighborHalfTreeMultiset]; rw [huniv, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun y _ ↦
    Quotient.sound ⟨rootedSubgraphIsoOfGraphIsoHalfTree g p y.1⟩
/-- Decomposition of `neighborHalfTreeMultiset` at `p₀ · e` into backward and forward
half-trees. -/
theorem neighborHalfTreeMultiset_cons (p₀ : Quiver.UnfoldingVertex R)
    {v : V} (e : p₀.target ⟶ v) [Fintype (Quiver.Star v)]
    [Fintype ((Quiver.unfoldingUnderlyingGraph R).neighborSet ⟨v, p₀.path.cons e⟩)] :
    neighborHalfTreeMultiset ⟨v, p₀.path.cons e⟩ =
      {Quotient.mk (halfTreeSetoid R) (backOrientedEdge p₀ e)} +
        (Finset.univ : Finset (Quiver.Star v)).val.map
          (fun s ↦ Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge ⟨v, p₀.path.cons e⟩ s)) := by
  have huniv : (Finset.univ : Finset ((Quiver.unfoldingUnderlyingGraph R).neighborSet
      ⟨v, p₀.path.cons e⟩)) = (Finset.univ : Finset (Unit ⊕ Quiver.Star v)).map
        (Quiver.unfoldingNeighborSetConsEquiv p₀ e).symm.toEmbedding := by ext; simp
  dsimp [neighborHalfTreeMultiset]
  rw [huniv, Finset.map_val, ← Finset.univ_disjSum_univ, Finset.val_disjSum,
    Multiset.map_map, Multiset.map_disjSum]
  exact congrArg ({Quotient.mk (halfTreeSetoid R) (backOrientedEdge p₀ e)} + ·)
    (Multiset.map_congr rfl fun (s : Quiver.Star v) _ ↦ by rcases s with ⟨_, _⟩; rfl)
/-- Assemble an automorphism of `Quiver.unfoldingUnderlyingGraph R` sending `p₀ · ep` to `q₀ · eq`
from a rooted isomorphism between their backward half-trees. -/
noncomputable def glueConsHalfTrees {v : V} (p₀ q₀ : Quiver.UnfoldingVertex R)
    (ep : p₀.target ⟶ v) (eq : q₀.target ⟶ v)
    (φ_back : RootedSubgraphIso (Quiver.unfoldingUnderlyingGraph R)
      (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R) ⟨v, p₀.path.cons ep⟩ p₀) p₀
      (Quiver.unfoldingUnderlyingGraph R)
      (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R)
        ⟨v, q₀.path.cons eq⟩ q₀) q₀) :
    Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R :=
  let p : Quiver.UnfoldingVertex R := ⟨v, p₀.path.cons ep⟩
  let q : Quiver.UnfoldingVertex R := ⟨v, q₀.path.cons eq⟩
  let hT := Quiver.isTree_unfoldingUnderlyingGraph R
  glueIndexedHalfTrees hT hT p q (Quiver.unfoldingNeighborSetConsEquiv p₀ ep).symm
    (Quiver.unfoldingNeighborSetConsEquiv q₀ eq).symm fun
      | .inl _ => φ_back | .inr ⟨u, a⟩ => forwardHalfTreeIsoCongr p q ⟨u, a⟩ ⟨u, a⟩ rfl
/-- Center evaluation lemma for `glueConsHalfTrees`. -/
@[simp] theorem glueConsHalfTrees_center {v : V} (p₀ q₀ : Quiver.UnfoldingVertex R)
    (ep : p₀.target ⟶ v) (eq : q₀.target ⟶ v)
    (φ_back : RootedSubgraphIso (Quiver.unfoldingUnderlyingGraph R)
      (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R) ⟨v, p₀.path.cons ep⟩ p₀) p₀
      (Quiver.unfoldingUnderlyingGraph R)
      (SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R)
        ⟨v, q₀.path.cons eq⟩ q₀) q₀) :
    glueConsHalfTrees p₀ q₀ ep eq φ_back ⟨v, p₀.path.cons ep⟩ = ⟨v, q₀.path.cons eq⟩ := by
  dsimp [glueConsHalfTrees]; exact glueIndexedHalfTrees_center _ _ _ _ _ _ _
/-- If two non-empty unfolding paths `p, q : Quiver.UnfoldingVertex R` terminate at `v` and yield
isomorphic re-rooted trees, there is a rooted isomorphism sending `unfoldingAppend p r` to
`unfoldingAppend q r` for every `r : Quiver.UnfoldingVertex v`. -/
theorem exists_reroot_iso_fixing_subtree [∀ u : V, Finite (Quiver.Star u)]
    {v : V} {p q : Quiver.UnfoldingVertex R}
    (hp_pos : 0 < p.path.length) (hq_pos : 0 < q.path.length)
    (hp : p.target = v) (hq : q.target = v)
    (hiso : Nonempty (Quiver.RootedEquiv (UnfoldingTreeReroot p) (unfoldingTreeRerootRoot p)
      (UnfoldingTreeReroot q) (unfoldingTreeRerootRoot q))) :
    ∃ φ : Quiver.RootedEquiv (UnfoldingTreeReroot p) (unfoldingTreeRerootRoot p)
        (UnfoldingTreeReroot q) (unfoldingTreeRerootRoot q),
      ∀ r : Quiver.UnfoldingVertex v,
        φ.objEquiv (unfoldingAppend p (hp ▸ r)) = unfoldingAppend q (hq ▸ r) := by
  classical
  rcases p with ⟨tp, _ | @⟨u₁, _, pp₀, ep⟩⟩; · simp at hp_pos
  rcases q with ⟨tq, _ | @⟨u₂, _, qp₀, eq⟩⟩; · simp at hq_pos
  dsimp at hp hq; cases hp; cases hq
  let p₀ : Quiver.UnfoldingVertex R := ⟨u₁, pp₀⟩; let q₀ : Quiver.UnfoldingVertex R := ⟨u₂, qp₀⟩
  let p : Quiver.UnfoldingVertex R := ⟨v, p₀.path.cons ep⟩
  let q : Quiver.UnfoldingVertex R := ⟨v, q₀.path.cons eq⟩
  let T := Quiver.unfoldingUnderlyingGraph R
  obtain ⟨g, hg⟩ := unfoldingAutOfRerootIso hiso.some
  let _ : Fintype (Quiver.Star v) := Fintype.ofFinite _
  let eqNp := Quiver.unfoldingNeighborSetConsEquiv p₀ ep
  let eqNq := Quiver.unfoldingNeighborSetConsEquiv q₀ eq
  let _ : Fintype (T.neighborSet p) := Fintype.ofEquiv _ eqNp.symm
  let _ : Fintype (T.neighborSet q) := Fintype.ofEquiv _ eqNq.symm
  have hmult := neighborHalfTreeMultiset_eq_of_aut g p q hg
  rw [neighborHalfTreeMultiset_cons p₀ ep, neighborHalfTreeMultiset_cons q₀ eq,
    Multiset.map_congr rfl fun s _ ↦ halfTreeQuot_fwd_eq_of_star_eq p q s s rfl] at hmult
  obtain ⟨φ_back⟩ := Quotient.exact (Multiset.singleton_inj.mp (add_right_cancel hmult))
  let hTree := Quiver.isTree_unfoldingUnderlyingGraph R
  let g' := glueConsHalfTrees p₀ q₀ ep eq φ_back
  have hg'_center : g' p = q := glueConsHalfTrees_center p₀ q₀ ep eq φ_back
  refine ⟨rerootIsoOfUnfoldingAut g' hg'_center, fun r ↦ ?_⟩
  change g' (unfoldingAppend p r) = unfoldingAppend q r
  by_cases hr_len : r.path.length = 0
  · rcases r with ⟨tr, rp⟩; dsimp at hr_len
    obtain rfl : v = tr := Quiver.Path.eq_of_length_zero rp hr_len
    obtain rfl : rp = .nil := Quiver.Path.eq_nil_of_length_zero rp hr_len
    simpa [unfoldingAppend] using hg'_center
  · obtain ⟨⟨sv, se⟩, ⟨r', hr'⟩⟩ := pathSplitFirst r.path (Nat.pos_of_ne_zero hr_len)
    let s : Quiver.Star v := ⟨sv, se⟩
    have hx_mem :
        unfoldingAppend p r ∈ SimpleGraph.orientedHalfTree T p (eqNp.symm (.inr s)).1 := by
      change unfoldingAppend p r ∈ SimpleGraph.orientedHalfTree T p ⟨sv, p.path.cons se⟩
      rw [halfTree_cons_eq_prefix]
      exact ⟨r', by simp [unfoldingAppend, hr', ← Quiver.Path.comp_assoc]⟩
    change glueIndexedHalfTrees hTree hTree p q eqNp.symm eqNq.symm _ (unfoldingAppend p r) = _
    rw [glueIndexedHalfTrees_apply_branch hTree hTree p q eqNp.symm eqNq.symm _ (.inr s) hx_mem]
    let r_sub : Quiver.UnfoldingVertex sv := ⟨r.target, r'⟩
    have h_app_p : unfoldingAppend ⟨sv, p.path.cons se⟩ r_sub = unfoldingAppend p r :=
      Quiver.UnfoldingVertex.ext rfl (heq_of_eq (by
        simp [r_sub, unfoldingAppend, hr', ← Quiver.Path.comp_assoc]))
    have hpair : (forwardHalfTreeIso p s).toEquiv.symm ⟨unfoldingAppend p r, hx_mem⟩ =
        ⟨r_sub, trivial⟩ :=
      (congrArg (forwardHalfTreeIso p s).toEquiv.symm (Subtype.ext h_app_p)).symm.trans
        ((forwardHalfTreeIso p s).toEquiv.symm_apply_apply ⟨r_sub, trivial⟩)
    change ((forwardHalfTreeIso q s).toEquiv
      ((forwardHalfTreeIso p s).toEquiv.symm ⟨unfoldingAppend p r, hx_mem⟩)).1 = _
    rw [hpair]; change unfoldingAppend ⟨sv, q.path.cons se⟩ r_sub = unfoldingAppend q r
    exact Quiver.UnfoldingVertex.ext rfl (heq_of_eq (by
      simp [r_sub, unfoldingAppend, hr', ← Quiver.Path.comp_assoc]))
end UnfoldingHalfTrees

/-! ### 2. Right-Cancellation of Path Suffixes and Loop Squares -/

section RightCancellation
variable {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)] {R : V}
/-- One-step right-cancellation on unfolding trees along arrows into a common target `w`. -/
theorem reroot_iso_of_cons {p₁ p₂ : Quiver.UnfoldingVertex R} {w : V}
    (e₁ : p₁.target ⟶ w) (e₂ : p₂.target ⟶ w)
    (hiso : Nonempty (Quiver.RootedEquiv
      (UnfoldingTreeReroot ⟨w, p₁.path.cons e₁⟩) (unfoldingTreeRerootRoot ⟨w, p₁.path.cons e₁⟩)
      (UnfoldingTreeReroot ⟨w, p₂.path.cons e₂⟩) (unfoldingTreeRerootRoot ⟨w, p₂.path.cons e₂⟩))) :
    Nonempty (Quiver.RootedEquiv (UnfoldingTreeReroot p₁) (unfoldingTreeRerootRoot p₁)
      (UnfoldingTreeReroot p₂) (unfoldingTreeRerootRoot p₂)) := by
  let c₁ : Quiver.UnfoldingVertex R := ⟨w, p₁.path.cons e₁⟩
  let c₂ : Quiver.UnfoldingVertex R := ⟨w, p₂.path.cons e₂⟩
  obtain ⟨φ, hφ⟩ := exists_reroot_iso_fixing_subtree
    (p := c₁) (q := c₂) (v := w) (by simp [c₁]) (by simp [c₂]) rfl rfl hiso
  let g := (unfoldingAutOfRerootIso φ).1
  have hgc : g c₁ = c₂ := (unfoldingAutOfRerootIso φ).2
  have hp₁_adj : (Quiver.unfoldingUnderlyingGraph R).Adj c₂ (g p₁) := by
    rw [← hgc, g.map_adj_iff]; exact (unfoldingUnderlyingGraph_adj_cons p₁ e₁).symm
  have hgp₁ : g p₁ = p₂ := by
    rcases Quiver.unfoldingUnderlyingGraph_adj.mp hp₁_adj with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exfalso
      let r : Quiver.UnfoldingVertex w := ⟨(g p₁).target, Quiver.Path.nil.cons f.down.arrow⟩
      have hfix : g (unfoldingAppend c₁ r) = unfoldingAppend c₂ r := by
        have h1 := hφ r; exact (unfoldingAutOfRerootIso_apply φ _).trans h1
      have hf : unfoldingAppend c₂ r = g p₁ := Quiver.UnfoldingVertex.ext rfl
        (heq_of_eq (by simpa [r, unfoldingAppend, c₂] using f.down.eq_cons.symm))
      rw [hf] at hfix
      have hfix' : g ⟨(g p₁).target, c₁.path.cons f.down.arrow⟩ = g p₁ := by
        dsimp only [r] at hfix; rwa [unfoldingAppend_nil_cons] at hfix
      have hlen := congrArg (fun q : Quiver.UnfoldingVertex R ↦ q.path.length) (g.injective hfix')
      simp only [c₁, Quiver.Path.length_cons] at hlen; omega
    · have heq : p₂.path.cons e₂ = (g p₁).path.cons f.down.arrow := f.down.eq_cons
      exact (Quiver.UnfoldingVertex.ext (Quiver.Path.obj_eq_of_cons_eq_cons heq)
        (Quiver.Path.heq_of_cons_eq_cons heq)).symm
  exact ⟨rerootIsoOfUnfoldingAut g hgp₁⟩
/-- Multi-step right-cancellation of a shared directed path suffix `s` on unfolding trees. -/
theorem reroot_iso_of_comp_right {u w : V} {p₁ p₂ : Quiver.UnfoldingVertex R}
    (hp₁ : p₁.target = u) (hp₂ : p₂.target = u) (s : Quiver.Path u w)
    (hiso : Nonempty (Quiver.RootedEquiv
      (UnfoldingTreeReroot ⟨w, (hp₁ ▸ p₁.path).comp s⟩)
      (unfoldingTreeRerootRoot ⟨w, (hp₁ ▸ p₁.path).comp s⟩)
      (UnfoldingTreeReroot ⟨w, (hp₂ ▸ p₂.path).comp s⟩)
      (unfoldingTreeRerootRoot ⟨w, (hp₂ ▸ p₂.path).comp s⟩))) :
    Nonempty (Quiver.RootedEquiv (UnfoldingTreeReroot p₁) (unfoldingTreeRerootRoot p₁)
      (UnfoldingTreeReroot p₂) (unfoldingTreeRerootRoot p₂)) := by
  rcases p₁ with ⟨t₁, q₁⟩; rcases p₂ with ⟨t₂, q₂⟩; dsimp at hp₁ hp₂; cases hp₁; cases hp₂
  induction s with
  | nil => exact hiso
  | @cons b c s₀ e ih =>
    apply ih; apply reroot_iso_of_cons (p₁ := ⟨b, q₁.comp s₀⟩) (p₂ := ⟨b, q₂.comp s₀⟩) e e
    dsimp only at hiso; rwa [Quiver.Path.comp_cons, Quiver.Path.comp_cons] at hiso
/-- Loop-square cancellation: if re-rooting at `p · r` is isomorphic to re-rooting at `p · r · r`,
then re-rooting at `p` is isomorphic to re-rooting at `p · r`. -/
theorem reroot_iso_of_loop_sq {v : V} (p : Quiver.UnfoldingVertex R) (hp : p.target = v)
    (r : Quiver.Path v v)
    (hiso : Nonempty (Quiver.RootedEquiv
      (UnfoldingTreeReroot ⟨v, (hp ▸ p.path).comp r⟩)
      (unfoldingTreeRerootRoot ⟨v, (hp ▸ p.path).comp r⟩)
      (UnfoldingTreeReroot ⟨v, ((hp ▸ p.path).comp r).comp r⟩)
      (unfoldingTreeRerootRoot ⟨v, ((hp ▸ p.path).comp r).comp r⟩))) :
    Nonempty (Quiver.RootedEquiv (UnfoldingTreeReroot p) (unfoldingTreeRerootRoot p)
      (UnfoldingTreeReroot ⟨v, (hp ▸ p.path).comp r⟩)
      (unfoldingTreeRerootRoot ⟨v, (hp ▸ p.path).comp r⟩)) := by
  rcases p with ⟨tp, pp⟩; dsimp at hp; cases hp
  exact reroot_iso_of_comp_right (p₁ := ⟨v, pp⟩) (p₂ := ⟨v, pp.comp r⟩) rfl rfl r hiso
end RightCancellation

end Papers.arxiv_2507_07503
