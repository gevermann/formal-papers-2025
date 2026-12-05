module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22302.Subproblems

/-!
# Root-Branch Multiset Decomposition and Explicit Grafting

Formalizes the root-branch multiset decomposition, explicit grafting of finite families of rooted
tree-like multigraphs, and structural-invariant characterizations of Naveed Ahmed Azam and Seemab
Hayat, *"Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
Multiple Edges"* (`arXiv:2510.22302v1`), in `namespace Papers.arxiv_2510_22302`:
- Root branches: `branchPair`, `rootBranches`, `Iso.rootBranches_eq`, `IsoClass.rootBranches`,
  `IsoClass.ext_rootBranches`.
- Explicit grafting: `graftGraph`, `isTree_graftGraph`, `graft`, `graftDescendantIso`,
  `graft_rootBranches`, `IsoClass.rootDecompEquiv`.
- Invariants via `rootBranches`: `vertexCount_eq_rootBranches`, `totalSelfLoops_eq_rootBranches`,
  `totalMultEdges_eq_rootBranches`, `maxVertices_eq_rootBranches` ..
  `maxRootMultEdges_eq_rootBranches`, and simultaneous attainment
  `exists_mem_rootBranches_eq_max_of_two_le_vertexCount`.
-/

public section

namespace Papers.arxiv_2510_22302
open SimpleGraph
namespace RootedTreeMultigraph

/-! ### 1. Root Branch Multiset Decomposition and Injectivity on `IsoClass` -/

section RootBranches
variable {V W : Type*}

/-- The pair `(e(r_P v), [P_v]) : ℕ × IsoClass` recording the root-to-child additional edge
multiplicity and the isomorphism class of the descendant subgraph `P_v` at `v`. -/
noncomputable def branchPair (P : RootedTreeMultigraph V) [Fintype V] (v : V) : ℕ × IsoClass :=
  by classical exact (P.rootEdgeMult v, (P.descendantSubgraph v).toIsoClass)

theorem branchPair_def (P : RootedTreeMultigraph V) [Fintype V] (v : V)
    [Fintype (P.isTree.sector P.root v)] : P.branchPair v =
      (P.rootEdgeMult v, (P.descendantSubgraph v).toIsoClass) := by unfold branchPair; congr!
@[simp, grind =] theorem branchPair_fst (P : RootedTreeMultigraph V) [Fintype V] (v : V) :
    (P.branchPair v).1 = P.rootEdgeMult v := by unfold branchPair; rfl
@[simp, grind =] theorem branchPair_snd (P : RootedTreeMultigraph V) [Fintype V] (v : V)
    [Fintype (P.isTree.sector P.root v)] :
    (P.branchPair v).2 = (P.descendantSubgraph v).toIsoClass := by unfold branchPair; congr!

/-- The multiset of root-child branch pairs `(e(r_P v), [P_v])` of a finite rooted tree-like
multigraph `P` over all neighbors `v ∈ N(r_P)` of the root. -/
noncomputable def rootBranches (P : RootedTreeMultigraph V) [Fintype V] :
    Multiset (ℕ × IsoClass) := P.rootNeighbors.val.map P.branchPair

theorem rootBranches_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.rootBranches = P.rootNeighbors.val.map P.branchPair := by unfold rootBranches; rfl
@[simp] theorem card_rootBranches (P : RootedTreeMultigraph V) [Fintype V] :
    P.rootBranches.card = P.rootNeighbors.card := by
  rw [rootBranches_def, Multiset.card_map, Finset.card_def]

namespace Iso
variable [Fintype V] [Fintype W] {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W}

/-- A rooted tree-like multigraph isomorphism preserves `branchPair` at every vertex. -/
@[simp, grind =] theorem branchPair_eq (e : P.Iso Q) (v : V) :
    Q.branchPair (e v) = P.branchPair v := by
  classical
  ext; · exact e.map_rootEdgeMult v
  rw [branchPair_snd, branchPair_snd, toIsoClass_eq_iff]; exact ⟨(e.restrictDescendant v).symm⟩

/-- A rooted tree-like multigraph isomorphism maps `P.rootNeighbors` onto `Q.rootNeighbors`. -/
theorem map_rootNeighbors (e : P.Iso Q) :
    P.rootNeighbors.map e.toTreeRootedIso.toEquiv.toEmbedding = Q.rootNeighbors := by
  ext w; rw [Finset.mem_map, mem_rootNeighbors_iff]; constructor
  · rintro ⟨v, hv, rfl⟩; rw [mem_rootNeighbors_iff] at hv
    change Q.graph.Adj Q.root (e v); rw [← e.map_root, e.map_adj_iff]; exact hv
  · intro hw; refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_rootNeighbors_iff, ← e.map_adj_iff, e.map_root, e.apply_symm_apply]; exact hw

/-- Isomorphic finite rooted tree-like multigraphs have identical multisets of root branches. -/
theorem rootBranches_eq (e : P.Iso Q) : P.rootBranches = Q.rootBranches := by
  rw [rootBranches_def, rootBranches_def, ← e.map_rootNeighbors, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ (e.branchPair_eq v).symm
end Iso

namespace IsoClass
/-- The multiset of root-child branch pairs `(e(r_P v), [P_v])` lifted to `IsoClass`. -/
noncomputable def rootBranches (c : IsoClass) : Multiset (ℕ × IsoClass) :=
  Quotient.liftOn c (fun a ↦ a.2.rootBranches) fun _ _ ⟨e⟩ ↦ e.rootBranches_eq

@[simp, grind =] theorem rootBranches_toIsoClass [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.rootBranches = P.rootBranches := by
  unfold rootBranches; exact (P.isoEquivMap (Fintype.equivFin V)).symm.rootBranches_eq
end IsoClass

private theorem exists_equiv_of_multiset_map_eq {α β γ : Type*} (s : Finset α) (t : Finset β)
    (f : α → γ) (g : β → γ) (h : s.val.map f = t.val.map g) :
    ∃ e : {x // x ∈ s} ≃ {y // y ∈ t}, ∀ x : {x // x ∈ s}, f x.1 = g (e x).1 := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have ht : t = ∅ := by rw [← Finset.val_eq_zero, ← Multiset.map_eq_zero (f := g), ← h]; rfl
    subst ht; exact ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ (Finset.notMem_empty x.1 x.2).elim⟩
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at h
    rcases Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self (f a) _) with ⟨b, hb, hgb⟩
    have ht_cons : t.val = b ::ₘ (t.erase b).val := by
      rw [← Finset.insert_val_of_notMem (Finset.notMem_erase b t), Finset.insert_erase hb]
    rw [ht_cons, Multiset.map_cons, hgb, Multiset.cons_inj_right] at h
    obtain ⟨e', he'⟩ := ih (t.erase b) h
    let toFun : {x // x ∈ insert a s} → {y // y ∈ t} := fun x ↦
      if hxa : x.1 = a then ⟨b, hb⟩
      else ⟨(e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxa⟩).1,
        Finset.mem_of_mem_erase (e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxa⟩).2⟩
    let invFun : {y // y ∈ t} → {x // x ∈ insert a s} := fun y ↦
      if hyb : y.1 = b then ⟨a, Finset.mem_insert_self a s⟩
      else ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hyb, y.2⟩⟩).1,
        Finset.mem_insert_of_mem (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hyb, y.2⟩⟩).2⟩
    refine ⟨⟨toFun, invFun, fun ⟨x, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · ext; dsimp [toFun, invFun]; split_ifs with hxa h1 h2
      exacts [hxa.symm, (h1 rfl).elim,
        (Finset.ne_of_mem_erase
          (e' ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩).2 h2).elim,
        congrArg Subtype.val
          (e'.symm_apply_apply ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩)]
    · ext; dsimp [toFun, invFun]; split_ifs with hyb h1 h2
      exacts [hyb.symm, (h1 rfl).elim,
        (ha (h2 ▸ (e'.symm ⟨y, Finset.mem_erase.mpr ⟨hyb, hy⟩⟩).2)).elim,
        congrArg Subtype.val (e'.apply_symm_apply ⟨y, Finset.mem_erase.mpr ⟨hyb, hy⟩⟩)]
    · dsimp [toFun]; split_ifs with hxa
      exacts [hxa ▸ hgb.symm, he' ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩]

/-- Two isomorphism classes of finite rooted tree-like multigraphs are equal if they have the same
root self-loop count and the same multiset of root branches. -/
theorem IsoClass.ext_rootBranches {c₁ c₂ : IsoClass}
    (hs : c₁.rootSelfLoops = c₂.rootSelfLoops) (hb : c₁.rootBranches = c₂.rootBranches) :
    c₁ = c₂ := by
  classical
  obtain ⟨n₁, P, rfl⟩ := c₁.exists_rep; obtain ⟨n₂, Q, rfl⟩ := c₂.exists_rep
  rw [rootSelfLoops_toIsoClass, rootSelfLoops_toIsoClass] at hs
  rw [rootBranches_toIsoClass, rootBranches_toIsoClass, rootBranches_def, rootBranches_def] at hb
  obtain ⟨e₀, he₀⟩ := exists_equiv_of_multiset_map_eq P.rootNeighbors Q.rootNeighbors
    P.branchPair Q.branchPair hb
  let eP : P.isTree.children P.root P.root ≃ {x // x ∈ P.rootNeighbors} :=
    Equiv.subtypeEquivRight fun v ↦ by
      rw [P.isTree.mem_children_iff, ← P.isChild_def, P.mem_rootNeighbors_iff_isChild]
  let eQ : Q.isTree.children Q.root Q.root ≃ {y // y ∈ Q.rootNeighbors} :=
    Equiv.subtypeEquivRight fun w ↦ by
      rw [Q.isTree.mem_children_iff, ← Q.isChild_def, Q.mem_rootNeighbors_iff_isChild]
  let e₁ := (eP.trans e₀).trans eQ.symm
  have hpair (u : P.isTree.children P.root P.root) :
      P.branchPair u.1 = Q.branchPair (e₁ u).1 := he₀ (eP u)
  have hedge (u : P.isTree.children P.root P.root) :
      Q.rootEdgeMult (e₁ u).1 = P.rootEdgeMult u.1 := congrArg Prod.fst (hpair u).symm
  have hiso (u : P.isTree.children P.root P.root) :
      Nonempty ((P.descendantSubgraph u.1).Iso (Q.descendantSubgraph (e₁ u).1)) := by
    rw [← toIsoClass_eq_iff, ← branchPair_snd P u.1, ← branchPair_snd Q (e₁ u).1]
    exact congrArg Prod.snd (hpair u)
  rw [toIsoClass_eq_iff]
  exact ⟨Iso.mkFirstLevel hs.symm e₁ (fun u ↦ Classical.choice (hiso u)) hedge⟩
end RootBranches

/-! ### 2. Explicit Grafting of a Finite Family of Rooted Tree-like Multigraphs -/

section Grafting
variable {r : ℕ} {U : Fin r → Type*}

/-- Adjacency relation on `Unit ⊕ Σ i : Fin r, U i` obtained by grafting `T i` onto
`Sum.inl ()`. -/
def graftAdj (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (Unit ⊕ Σ i : Fin r, U i) → (Unit ⊕ Σ i : Fin r, U i) → Prop
  | Sum.inl (), Sum.inl () => False
  | Sum.inl (), Sum.inr ⟨i, u⟩ => u = (T i).root
  | Sum.inr ⟨i, u⟩, Sum.inl () => u = (T i).root
  | Sum.inr ⟨i, u₁⟩, Sum.inr ⟨j, u₂⟩ => ∃ h : i = j, (T i).graph.Adj u₁ (h ▸ u₂)

/-- The simple graph on `Unit ⊕ Σ i : Fin r, U i` obtained by grafting `(T i).graph` onto a new
root `Sum.inl ()`. -/
def graftGraph (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    SimpleGraph (Unit ⊕ Σ i : Fin r, U i) where
  Adj := graftAdj T
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨⟩ | ⟨i, u₁⟩ <;> rcases y with ⟨⟩ | ⟨j, u₂⟩
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, ha⟩; exact ⟨rfl, ha.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨⟩ | ⟨i, u⟩; · exact h
    exact (T i).graph.loopless.irrefl u h.2⟩

@[simp] theorem graftGraph_adj_inl_inr (T : ∀ i : Fin r, RootedTreeMultigraph (U i))
    (i : Fin r) (u : U i) :
    (graftGraph T).Adj (Sum.inl ()) (Sum.inr ⟨i, u⟩) ↔ u = (T i).root := by
  unfold graftGraph graftAdj; rfl
@[simp] theorem graftGraph_adj_inr_inl (T : ∀ i : Fin r, RootedTreeMultigraph (U i))
    (i : Fin r) (u : U i) :
    (graftGraph T).Adj (Sum.inr ⟨i, u⟩) (Sum.inl ()) ↔ u = (T i).root := by
  unfold graftGraph graftAdj; rfl
@[simp] theorem graftGraph_adj_inr_inr (T : ∀ i : Fin r, RootedTreeMultigraph (U i))
    (i : Fin r) (u₁ u₂ : U i) :
    (graftGraph T).Adj (Sum.inr ⟨i, u₁⟩) (Sum.inr ⟨i, u₂⟩) ↔ (T i).graph.Adj u₁ u₂ := by
  unfold graftGraph graftAdj; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Canonical graph embedding of `(T i).graph` into `graftGraph T`. -/
abbrev graftInrHom (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) :
    (T i).graph →g graftGraph T where
  toFun u := Sum.inr ⟨i, u⟩
  map_rel' h := (graftGraph_adj_inr_inr T i _ _).mpr h

theorem graftInrHom_injective (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) :
    Function.Injective (graftInrHom T i) := fun _ _ h ↦
  eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2

private noncomputable def graftDepth (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (Unit ⊕ Σ i : Fin r, U i) → ℕ
  | Sum.inl () => 0
  | Sum.inr ⟨i, u⟩ => (T i).graph.vertexLength (T i).root u + 1

private noncomputable def graftParent (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (Unit ⊕ Σ i : Fin r, U i) → (Unit ⊕ Σ i : Fin r, U i)
  | Sum.inl () => Sum.inl ()
  | Sum.inr ⟨i, u⟩ => by
    classical exact if u = (T i).root then Sum.inl ()
      else Sum.inr ⟨i, (T i).isTree.treeParent (T i).root u⟩

private theorem graftParent_and_graftDepth_of_adj
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) {x y : Unit ⊕ Σ i : Fin r, U i}
    (hxy : (graftGraph T).Adj x y) :
    (graftParent T y = x ∧ graftDepth T y = graftDepth T x + 1) ∨
      (graftParent T x = y ∧ graftDepth T x = graftDepth T y + 1) := by
  unfold graftGraph graftAdj at hxy
  rcases x with ⟨⟩ | ⟨i, u₁⟩ <;> rcases y with ⟨⟩ | ⟨j, u₂⟩
  · exact hxy.elim
  · dsimp only at hxy; subst hxy; left; simp [graftParent, graftDepth]
  · dsimp only at hxy; subst hxy; right; simp [graftParent, graftDepth]
  · rcases hxy with ⟨rfl, hadj⟩
    rcases ((T i).isTree.adj_iff_isChild_or_isChild (o := (T i).root)).mp hadj with hc | hc
    · left; have hne : u₂ ≠ (T i).root := hc.ne_root
      simp [graftParent, graftDepth, hne, ((T i).isTree.treeParent_eq_iff hne).mpr hc,
        hc.vertexLength_eq]
    · right; have hne : u₁ ≠ (T i).root := hc.ne_root
      simp [graftParent, graftDepth, hne, ((T i).isTree.treeParent_eq_iff hne).mpr hc,
        hc.vertexLength_eq]

private theorem graftDepth_lt_of_isPath_cons
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) {u x v : Unit ⊕ Σ i : Fin r, U i}
    (hux : (graftGraph T).Adj u x) (q : (graftGraph T).Walk x v)
    (hp : (Walk.cons hux q).IsPath) (hpx : graftParent T x = u)
    (hdx : graftDepth T x = graftDepth T u + 1) : graftDepth T u < graftDepth T v := by
  induction q generalizing u with
  | nil => omega
  | @cons x y v hxy q' ih =>
    have hu_notMem : u ∉ (Walk.cons hxy q').support := ((Walk.cons_isPath_iff hux _).mp hp).2
    have hy_ne : y ≠ u := fun hyu ↦
      hu_notMem (hyu ▸ List.mem_cons_of_mem x (Walk.start_mem_support q'))
    rcases graftParent_and_graftDepth_of_adj T hxy with ⟨hpy, hdy⟩ | ⟨hpx', _⟩
    · have hlt := ih hxy hp.of_cons hpy hdy; omega
    · exact (hy_ne (hpx'.symm.trans hpx)).elim

private theorem not_isCycle_of_graftParent_eq
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) {v y : Unit ⊕ Σ i : Fin r, U i}
    (hvy : (graftGraph T).Adj v y) (q : (graftGraph T).Walk y v)
    (hc : (Walk.cons hvy q).IsCycle) (hpy : graftParent T y = v)
    (hdy : graftDepth T y = graftDepth T v + 1) : False := by
  obtain ⟨hq_path, hnot_edges⟩ := (Walk.cons_isCycle_iff _ _).mp hc
  rcases q with _ | @⟨_, z, _, hyz, q'⟩; · exact hvy.ne rfl
  have hzv : z ≠ v := fun hzv ↦ by
    apply hnot_edges; rw [Walk.edges_cons, List.mem_cons]; left; rw [hzv, Sym2.eq_swap]
  rcases graftParent_and_graftDepth_of_adj T hyz with ⟨hpz, hdz⟩ | ⟨hpy', _⟩
  · have hlt := graftDepth_lt_of_isPath_cons T hyz q' hq_path hpz hdz; omega
  · exact hzv (hpy'.symm.trans hpy)

/-- The canonical simple path in `graftGraph T` from `Sum.inl ()` to `Sum.inr ⟨i, u⟩`. -/
noncomputable def graftPathFromRootInr (T : ∀ i : Fin r, RootedTreeMultigraph (U i))
    (i : Fin r) (u : U i) : (graftGraph T).Walk (Sum.inl ()) (Sum.inr ⟨i, u⟩) :=
  Walk.cons (by simp : (graftGraph T).Adj (Sum.inl ()) (Sum.inr ⟨i, (T i).root⟩))
    (((T i).isTree.uniquePath (T i).root u).map (graftInrHom T i))

theorem support_graftPathFromRootInr (T : ∀ i : Fin r, RootedTreeMultigraph (U i))
    (i : Fin r) (u : U i) : (graftPathFromRootInr T i u).support =
      Sum.inl () :: (((T i).isTree.uniquePath (T i).root u).support.map fun w ↦
        Sum.inr ⟨i, w⟩) := by
  unfold graftPathFromRootInr; rw [Walk.support_cons, Walk.support_map]; rfl

theorem isPath_graftPathFromRootInr (T : ∀ i : Fin r, RootedTreeMultigraph (U i))
    (i : Fin r) (u : U i) : (graftPathFromRootInr T i u).IsPath := by
  unfold graftPathFromRootInr; rw [Walk.cons_isPath_iff]
  refine ⟨((T i).isTree.uniquePath_isPath (T i).root u).map (graftInrHom_injective T i), ?_⟩
  rw [Walk.support_map, List.mem_map]; rintro ⟨w, -, hw⟩; cases hw

/-- The grafted simple graph `graftGraph T` is a tree. -/
theorem isTree_graftGraph (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (graftGraph T).IsTree := by
  refine ⟨?_, fun v c hc ↦ ?_⟩
  · rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl (), fun x ↦ ?_⟩
    rcases x with ⟨⟩ | ⟨i, u⟩; exacts [Reachable.refl _, ⟨graftPathFromRootInr T i u⟩]
  · rcases c with _ | @⟨_, y, _, hvy, q⟩; · exact hc.not_nil Walk.Nil.nil
    rcases graftParent_and_graftDepth_of_adj T hvy with ⟨hpy, hdy⟩ | ⟨hpv, hdv⟩
    · exact not_isCycle_of_graftParent_eq T hvy q hc hpy hdy
    · obtain ⟨hq_path, hnot_edges⟩ := (Walk.cons_isCycle_iff _ _).mp hc
      have hc' : (Walk.cons hvy.symm q.reverse).IsCycle := by
        rw [Walk.cons_isCycle_iff]; refine ⟨hq_path.reverse, ?_⟩
        rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]; exact hnot_edges
      exact not_isCycle_of_graftParent_eq T hvy.symm q.reverse hc' hpv hdv

/-- Auxiliary two-variable function defining the additional edge multiplicities of `graft`. -/
noncomputable def graftEdgeMultAux (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (Unit ⊕ Σ i : Fin r, U i) → (Unit ⊕ Σ i : Fin r, U i) → ℕ
  | Sum.inl (), Sum.inl () => 0
  | Sum.inl (), Sum.inr ⟨i, u⟩ => by classical exact if u = (T i).root then k i else 0
  | Sum.inr ⟨i, u⟩, Sum.inl () => by classical exact if u = (T i).root then k i else 0
  | Sum.inr ⟨i, u₁⟩, Sum.inr ⟨j, u₂⟩ => by
    classical exact if h : i = j then (T i).edgeMult s(u₁, h ▸ u₂) else 0

theorem graftEdgeMultAux_symm (k : Fin r → ℕ) (T : ∀ i : Fin r, RootedTreeMultigraph (U i))
    (x y : Unit ⊕ Σ i : Fin r, U i) : graftEdgeMultAux k T x y = graftEdgeMultAux k T y x := by
  unfold graftEdgeMultAux
  rcases x with ⟨⟨⟩⟩ | ⟨i, u₁⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨j, u₂⟩
  · rfl
  · rfl
  · rfl
  · by_cases h : i = j
    · subst h; simp [(T i).edgeMult_comm u₁ u₂]
    · simp [h, Ne.symm h]

/-- The rooted tree-like multigraph obtained by grafting a finite family of rooted tree-like
multigraphs `T : ∀ i : Fin r, RootedTreeMultigraph (U i)` onto a new root `Sum.inl ()` with
root self-loop count `s₀` and root-to-child additional edge multiplicities `k : Fin r → ℕ`. -/
noncomputable def graft (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    RootedTreeMultigraph (Unit ⊕ Σ i : Fin r, U i) where
  graph := graftGraph T
  isTree := isTree_graftGraph T
  root := Sum.inl ()
  selfLoops
    | Sum.inl () => s₀
    | Sum.inr ⟨i, u⟩ => (T i).selfLoops u
  edgeMult := Sym2.lift ⟨graftEdgeMultAux k T, graftEdgeMultAux_symm k T⟩
  edgeMult_eq_zero_of_not_adj x y h := by
    change graftEdgeMultAux k T x y = 0; unfold graftEdgeMultAux
    rcases x with ⟨⟨⟩⟩ | ⟨i, u₁⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨j, u₂⟩
    · rfl
    · rw [graftGraph_adj_inl_inr] at h; dsimp only; split_ifs; rfl
    · rw [graftGraph_adj_inr_inl] at h; dsimp only; split_ifs; rfl
    · dsimp only; split_ifs with hij
      · subst hij; exact (T i).edgeMult_eq_zero_of_not_adj fun hadj ↦
          h ((graftGraph_adj_inr_inr T i u₁ u₂).mpr hadj)
      · rfl

@[simp] theorem graft_graph (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (graft s₀ k T).graph = graftGraph T := by unfold graft; rfl
@[simp] theorem graft_root (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (graft s₀ k T).root = Sum.inl () := by unfold graft; rfl
@[simp, grind =] theorem graft_selfLoops_inl (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (graft s₀ k T).selfLoops (Sum.inl ()) = s₀ := by unfold graft; rfl
@[simp, grind =] theorem graft_selfLoops_inr (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) (u : U i) :
    (graft s₀ k T).selfLoops (Sum.inr ⟨i, u⟩) = (T i).selfLoops u := by unfold graft; rfl
@[simp, grind =] theorem graft_edgeMult_root_inr (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) :
    (graft s₀ k T).edgeMult s(Sum.inl (), Sum.inr ⟨i, (T i).root⟩) = k i := by
  unfold graft graftEdgeMultAux; simp
@[simp, grind =] theorem graft_rootEdgeMult_inr (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) :
    (graft s₀ k T).rootEdgeMult (Sum.inr ⟨i, (T i).root⟩) = k i := by
  rw [rootEdgeMult_def, graft_root, graft_edgeMult_root_inr]
@[simp, grind =] theorem graft_edgeMult_inr_inr (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) (u₁ u₂ : U i) :
    (graft s₀ k T).edgeMult s(Sum.inr ⟨i, u₁⟩, Sum.inr ⟨i, u₂⟩) = (T i).edgeMult s(u₁, u₂) := by
  unfold graft graftEdgeMultAux; simp

/-- Support of the unique geodesic path from `Sum.inl ()` to `Sum.inr ⟨i, u⟩` in
`graft s₀ k T`. -/
theorem support_graft_uniquePath_inr (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) (u : U i) :
    ((graft s₀ k T).isTree.uniquePath (graft s₀ k T).root (Sum.inr ⟨i, u⟩)).support =
      Sum.inl () :: (((T i).isTree.uniquePath (T i).root u).support.map fun w ↦
        Sum.inr ⟨i, w⟩) := by
  unfold graft
  rw [← (isTree_graftGraph T).uniquePath_eq_of_isPath (isPath_graftPathFromRootInr T i u),
    support_graftPathFromRootInr]

/-- The sector of the `i`-th root child `Sum.inr ⟨i, (T i).root⟩` in `graft s₀ k T` consists
precisely of `Sum.inr ⟨i, u⟩` for `u : U i`. -/
theorem mem_sector_graft_inr_root_iff (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r)
    (x : Unit ⊕ Σ j : Fin r, U j) :
    x ∈ (graft s₀ k T).isTree.sector (graft s₀ k T).root (Sum.inr ⟨i, (T i).root⟩) ↔
      ∃ u : U i, x = Sum.inr ⟨i, u⟩ := by
  rw [IsTree.mem_sector_iff, IsTree.isAncestor_def]
  rcases x with ⟨⟩ | ⟨j, u⟩
  · rw [← graft_root s₀ k T]; constructor
    · intro h; rw [(graft s₀ k T).isTree.uniquePath_self] at h
      simp only [Walk.support_nil, List.mem_singleton, graft_root] at h; cases h
    · rintro ⟨_, h⟩; cases h
  · rw [support_graft_uniquePath_inr, List.mem_cons, List.mem_map]
    refine ⟨?_, fun ⟨u', hu'⟩ ↦ ?_⟩
    · rintro (h | ⟨w, -, hw⟩); · cases h
      obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hw); exact ⟨u, rfl⟩
    · obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hu')
      exact Or.inr ⟨(T j).root, (T j).isTree.isAncestor_root (T j).root u, rfl⟩

/-- The descendant subgraph of `graft s₀ k T` at `Sum.inr ⟨i, (T i).root⟩` is canonically
isomorphic to `T i`. -/
noncomputable def graftDescendantIso (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) :
    ((graft s₀ k T).descendantSubgraph (Sum.inr ⟨i, (T i).root⟩)).Iso (T i) := by
  let sec := (graft s₀ k T).isTree.sector (graft s₀ k T).root (Sum.inr ⟨i, (T i).root⟩)
  have hmem (u : U i) : Sum.inr ⟨i, u⟩ ∈ sec :=
    (mem_sector_graft_inr_root_iff s₀ k T i _).mpr ⟨u, rfl⟩
  let e : sec ≃ U i :=
    { toFun := fun x ↦ Classical.choose ((mem_sector_graft_inr_root_iff s₀ k T i x.1).mp x.2)
      invFun := fun u ↦ ⟨Sum.inr ⟨i, u⟩, hmem u⟩
      left_inv := fun x ↦ Subtype.ext
        (Classical.choose_spec ((mem_sector_graft_inr_root_iff s₀ k T i x.1).mp x.2)).symm
      right_inv := fun u ↦ graftInrHom_injective T i
        (Classical.choose_spec ((mem_sector_graft_inr_root_iff s₀ k T i _).mp (hmem u))).symm }
  have he_val (x : sec) : Sum.inr ⟨i, e x⟩ = x.1 :=
    (Classical.choose_spec ((mem_sector_graft_inr_root_iff s₀ k T i x.1).mp x.2)).symm
  exact
    { toTreeRootedIso :=
        { toEquiv := e
          map_rel_iff' := fun {x y} ↦ by
            change (T i).graph.Adj (e x) (e y) ↔ (graft s₀ k T).graph.Adj x.1 y.1
            rw [congrFun (congrFun (congrArg SimpleGraph.Adj (graft_graph s₀ k T)) x.1) y.1,
              ← he_val x, ← he_val y, graftGraph_adj_inr_inr]
          map_root' := graftInrHom_injective T i
            (he_val ((graft s₀ k T).descendantSubgraph (Sum.inr ⟨i, (T i).root⟩)).root) }
      map_selfLoops' := fun x ↦ by
        change (T i).selfLoops (e x) = (graft s₀ k T).selfLoops x.1
        rw [← he_val x, graft_selfLoops_inr]
      map_edgeMult' := fun x y ↦ by
        change (T i).edgeMult s(e x, e y) = (graft s₀ k T).edgeMult s(x.1, y.1)
        rw [← he_val x, ← he_val y, graft_edgeMult_inr_inr] }

/-- Embedding `i : Fin r` as the `i`-th root neighbor `Sum.inr ⟨i, (T i).root⟩` of
`graft s₀ k T`. -/
def graftChildEmb (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    Fin r ↪ Unit ⊕ Σ i : Fin r, U i :=
  ⟨fun i ↦ Sum.inr ⟨i, (T i).root⟩, fun _ _ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1⟩

theorem graftChildEmb_apply (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) :
    graftChildEmb T i = Sum.inr ⟨i, (T i).root⟩ := by unfold graftChildEmb; rfl

@[simp] theorem graft_rootNeighbors [∀ i, Fintype (U i)] (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (graft s₀ k T).rootNeighbors = (Finset.univ : Finset (Fin r)).map (graftChildEmb T) := by
  ext x; rw [mem_rootNeighbors_iff, Finset.mem_map]
  rcases x with ⟨⟩ | ⟨i, u⟩
  · rw [graft_root, graft_graph]; constructor
    · intro h; exact ((graftGraph T).loopless.irrefl (Sum.inl ()) h).elim
    · rintro ⟨j, -, hj⟩; rw [graftChildEmb_apply] at hj; cases hj
  · simp only [graft_root, graft_graph, graftGraph_adj_inl_inr, Finset.mem_univ, true_and,
      graftChildEmb_apply]
    refine ⟨fun h ↦ h ▸ ⟨i, rfl⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hj); exact (eq_of_heq h).symm

@[simp, grind =] theorem graft_branchPair_inr [∀ i, Fintype (U i)] (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) (i : Fin r) :
    (graft s₀ k T).branchPair (Sum.inr ⟨i, (T i).root⟩) = (k i, (T i).toIsoClass) := by
  classical
  ext; · exact graft_rootEdgeMult_inr s₀ k T i
  rw [branchPair_snd, toIsoClass_eq_iff]; exact ⟨graftDescendantIso s₀ k T i⟩

/-- The root branches of `graft s₀ k T` are `(k i, (T i).toIsoClass)` over `i : Fin r`. -/
@[simp] theorem graft_rootBranches [∀ i, Fintype (U i)] (s₀ : ℕ) (k : Fin r → ℕ)
    (T : ∀ i : Fin r, RootedTreeMultigraph (U i)) :
    (graft s₀ k T).rootBranches =
      (Finset.univ : Finset (Fin r)).val.map fun i ↦ (k i, (T i).toIsoClass) := by
  rw [rootBranches_def, graft_rootNeighbors, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by
    rw [Function.comp_apply, graftChildEmb_apply, graft_branchPair_inr]

private theorem multiset_map_univ_fin_get {α : Type*} (L : List α) :
    (Finset.univ : Finset (Fin L.length)).val.map L.get = (L : Multiset α) := by
  have huniv : (Finset.univ : Finset (Fin L.length)).val = ↑(List.finRange L.length) := by
    ext i
    rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i), Multiset.coe_count,
      List.count_eq_one_of_mem (List.nodup_finRange L.length) (List.mem_finRange i)]
  rw [huniv, Multiset.map_coe, List.map_get_finRange]

/-- Surjectivity of `(IsoClass.rootSelfLoops, IsoClass.rootBranches)` onto
`ℕ × Multiset (ℕ × IsoClass)`. -/
theorem IsoClass.exists_rootSelfLoops_and_rootBranches_eq (s₀ : ℕ)
    (B : Multiset (ℕ × IsoClass)) :
    ∃ c : IsoClass, c.rootSelfLoops = s₀ ∧ c.rootBranches = B := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep B
  choose n T hT using fun i : Fin L.length ↦ (L.get i).2.exists_rep
  let k : Fin L.length → ℕ := fun i ↦ (L.get i).1
  refine ⟨(graft s₀ k T).toIsoClass,
    by rw [rootSelfLoops_toIsoClass, graft_root, graft_selfLoops_inl], ?_⟩
  rw [rootBranches_toIsoClass, graft_rootBranches,
    show (fun i : Fin L.length ↦ (k i, (T i).toIsoClass)) = L.get from
      funext fun i ↦ Prod.ext rfl (hT i)]
  exact multiset_map_univ_fin_get L

/-- The canonical root-branch decomposition equivalence `IsoClass ≃ ℕ × Multiset (ℕ × IsoClass)`
sending `[P]` to `(s(r_P), P.rootBranches)`. -/
noncomputable def IsoClass.rootDecompEquiv : IsoClass ≃ ℕ × Multiset (ℕ × IsoClass) :=
  Equiv.ofBijective (fun c ↦ (c.rootSelfLoops, c.rootBranches))
    ⟨fun _ _ h ↦ IsoClass.ext_rootBranches (congrArg Prod.fst h) (congrArg Prod.snd h),
      fun ⟨s₀, B⟩ ↦
        let ⟨c, hs, hb⟩ := IsoClass.exists_rootSelfLoops_and_rootBranches_eq s₀ B
        ⟨c, Prod.ext hs hb⟩⟩

@[simp, grind =] theorem IsoClass.rootDecompEquiv_apply (c : IsoClass) :
    c.rootDecompEquiv = (c.rootSelfLoops, c.rootBranches) := by unfold rootDecompEquiv; rfl
@[grind =] theorem IsoClass.rootDecompEquiv_fst (c : IsoClass) :
    c.rootDecompEquiv.1 = c.rootSelfLoops := by rw [rootDecompEquiv_apply]
@[grind =] theorem IsoClass.rootDecompEquiv_snd (c : IsoClass) :
    c.rootDecompEquiv.2 = c.rootBranches := by rw [rootDecompEquiv_apply]
@[simp, grind =] theorem IsoClass.rootSelfLoops_rootDecompEquiv_symm
    (p : ℕ × Multiset (ℕ × IsoClass)) :
    (IsoClass.rootDecompEquiv.symm p).rootSelfLoops = p.1 := by
  rw [← rootDecompEquiv_fst, Equiv.apply_symm_apply]
@[simp, grind =] theorem IsoClass.rootBranches_rootDecompEquiv_symm
    (p : ℕ × Multiset (ℕ × IsoClass)) :
    (IsoClass.rootDecompEquiv.symm p).rootBranches = p.2 := by
  rw [← rootDecompEquiv_snd, Equiv.apply_symm_apply]
end Grafting

/-! ### 3. Structural Invariants and Subproblem Maxima via `IsoClass.rootBranches` -/

section RootBranchInvariants
namespace IsoClass

/-- Vertex count decomposition on `IsoClass`:
$v(c) = 1 + \sum_{(k, d) \in \mathrm{rootBranches}(c)} v(d)$. -/
theorem vertexCount_eq_rootBranches (c : IsoClass) :
    c.vertexCount = 1 + (c.rootBranches.map fun b ↦ b.2.vertexCount).sum := by
  classical
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  rw [vertexCount_toIsoClass, rootBranches_toIsoClass, P.vertexCount_eq_one_add_sum_rootNeighbors,
    rootBranches_def, Multiset.map_map]
  change 1 + (P.rootNeighbors.val.map P.descendantVertexCount).sum = _
  congr 2; refine Multiset.map_congr rfl fun v _ ↦ ?_
  rw [Function.comp_apply, branchPair_snd, vertexCount_toIsoClass,
    P.descendantSubgraph_vertexCount]

/-- Total self-loop decomposition on `IsoClass`:
$s(c) = s(r_c) + \sum_{(k, d) \in \mathrm{rootBranches}(c)} s(d)$. -/
theorem totalSelfLoops_eq_rootBranches (c : IsoClass) :
    c.totalSelfLoops = c.rootSelfLoops + (c.rootBranches.map fun b ↦ b.2.totalSelfLoops).sum := by
  classical
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  rw [totalSelfLoops_toIsoClass, rootSelfLoops_toIsoClass, rootBranches_toIsoClass,
    P.totalSelfLoops_eq_root_add_sum_rootNeighbors, rootBranches_def, Multiset.map_map]
  change P.selfLoops P.root + (P.rootNeighbors.val.map P.descendantSelfLoops).sum = _
  congr 2; refine Multiset.map_congr rfl fun v _ ↦ ?_
  rw [Function.comp_apply, branchPair_snd, totalSelfLoops_toIsoClass,
    P.descendantSubgraph_totalSelfLoops]

/-- Total multiple-edge decomposition on `IsoClass`:
$e(c) = \sum_{(k, d) \in \mathrm{rootBranches}(c)} (e(d) + k)$. -/
theorem totalMultEdges_eq_rootBranches (c : IsoClass) :
    c.totalMultEdges = (c.rootBranches.map fun b ↦ b.2.totalMultEdges + b.1).sum := by
  classical
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  rw [totalMultEdges_toIsoClass, rootBranches_toIsoClass, P.totalMultEdges_eq_sum_rootNeighbors,
    rootBranches_def, Multiset.map_map]
  change (P.rootNeighbors.val.map fun v ↦ P.descendantMultEdges v + P.rootEdgeMult v).sum = _
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun v _ ↦ ?_)
  rw [Function.comp_apply, branchPair_fst, branchPair_snd, totalMultEdges_toIsoClass,
    P.descendantSubgraph_totalMultEdges]

/-- `c.vertexCount = 1` if and only if `c.rootBranches = 0`. -/
@[simp] theorem vertexCount_eq_one_iff_rootBranches_eq_zero (c : IsoClass) :
    c.vertexCount = 1 ↔ c.rootBranches = 0 := by
  rw [c.vertexCount_eq_rootBranches]; refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum : (c.rootBranches.map fun b ↦ b.2.vertexCount).sum = 0 := by omega
  by_contra hne; obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
  have hle : b.2.vertexCount ≤ (c.rootBranches.map fun b ↦ b.2.vertexCount).sum :=
    Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hb)
  have hpos := b.2.vertexCount_pos; omega

/-- Characterization of $\mathrm{Max}_{\mathrm{v}}(c)$ in terms of `c.rootBranches`. -/
theorem maxVertices_eq_rootBranches (c : IsoClass) :
    c.maxVertices = (c.rootBranches.map fun b ↦ b.2.vertexCount).sup := by
  classical
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  rw [maxVertices_toIsoClass, rootBranches_toIsoClass, P.maxVertices_def, rootBranches_def,
    Multiset.map_map, Finset.sup_def]
  exact congrArg Multiset.sup (Multiset.map_congr rfl fun v _ ↦ by simp)

/-- Characterization of $\mathrm{Max}_{\mathrm{s}}(c)$ in terms of `c.rootBranches`. -/
theorem maxSelfLoops_eq_rootBranches (c : IsoClass) :
    c.maxSelfLoops = ((c.rootBranches.filter fun b ↦ b.2.vertexCount = c.maxVertices).map
      fun b ↦ b.2.totalSelfLoops).sup := by
  classical
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  rw [maxSelfLoops_toIsoClass, maxVertices_toIsoClass, rootBranches_toIsoClass,
    P.maxSelfLoops_def, rootBranches_def, Multiset.filter_map, Multiset.map_map, Finset.sup_def,
    Finset.filter_val]
  exact congrArg Multiset.sup
    (Multiset.map_congr (Multiset.filter_congr fun _ _ ↦ by simp) fun _ _ ↦ by simp)

/-- Characterization of $\mathrm{Max}_{\mathrm{m}}(c)$ in terms of `c.rootBranches`. -/
theorem maxMultEdges_eq_rootBranches (c : IsoClass) :
    c.maxMultEdges = ((c.rootBranches.filter fun b ↦
      b.2.vertexCount = c.maxVertices ∧ b.2.totalSelfLoops = c.maxSelfLoops).map
      fun b ↦ b.2.totalMultEdges).sup := by
  classical
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  rw [maxMultEdges_toIsoClass, maxVertices_toIsoClass, maxSelfLoops_toIsoClass,
    rootBranches_toIsoClass, P.maxMultEdges_def, rootBranches_def, Multiset.filter_map,
    Multiset.map_map, Finset.sup_def, Finset.filter_val]
  exact congrArg Multiset.sup
    (Multiset.map_congr (Multiset.filter_congr fun _ _ ↦ by simp) fun _ _ ↦ by simp)

/-- Characterization of $\mathrm{Max}_{\mathrm{l}}(c)$ in terms of `c.rootBranches`. -/
theorem maxRootMultEdges_eq_rootBranches (c : IsoClass) :
    c.maxRootMultEdges = ((c.rootBranches.filter fun b ↦
      b.2.vertexCount = c.maxVertices ∧ b.2.totalSelfLoops = c.maxSelfLoops ∧
        b.2.totalMultEdges = c.maxMultEdges).map fun b ↦ b.1).sup := by
  classical
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  rw [maxRootMultEdges_toIsoClass, maxVertices_toIsoClass, maxSelfLoops_toIsoClass,
    maxMultEdges_toIsoClass, rootBranches_toIsoClass, P.maxRootMultEdges_def, rootBranches_def,
    Multiset.filter_map, Multiset.map_map, Finset.sup_def, Finset.filter_val]
  exact congrArg Multiset.sup
    (Multiset.map_congr (Multiset.filter_congr fun _ _ ↦ by simp) fun _ _ ↦ rfl)

/-- Every root branch `b ∈ c.rootBranches` satisfies `b.2.vertexCount ≤ c.maxVertices`. -/
theorem le_maxVertices_of_mem_rootBranches {c : IsoClass} {b : ℕ × IsoClass}
    (hb : b ∈ c.rootBranches) : b.2.vertexCount ≤ c.maxVertices := by
  rw [c.maxVertices_eq_rootBranches]; exact Multiset.le_sup (Multiset.mem_map_of_mem _ hb)

/-- Every root branch `b ∈ c.rootBranches` with `b.2.vertexCount = c.maxVertices` satisfies
`b.2.totalSelfLoops ≤ c.maxSelfLoops`. -/
theorem le_maxSelfLoops_of_mem_rootBranches {c : IsoClass} {b : ℕ × IsoClass}
    (hb : b ∈ c.rootBranches) (h1 : b.2.vertexCount = c.maxVertices) :
    b.2.totalSelfLoops ≤ c.maxSelfLoops := by
  rw [c.maxSelfLoops_eq_rootBranches]
  exact Multiset.le_sup (Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hb, h1⟩))

/-- Every root branch `b ∈ c.rootBranches` attaining `c.maxVertices` and `c.maxSelfLoops`
satisfies `b.2.totalMultEdges ≤ c.maxMultEdges`. -/
theorem le_maxMultEdges_of_mem_rootBranches {c : IsoClass} {b : ℕ × IsoClass}
    (hb : b ∈ c.rootBranches) (h1 : b.2.vertexCount = c.maxVertices)
    (h2 : b.2.totalSelfLoops = c.maxSelfLoops) : b.2.totalMultEdges ≤ c.maxMultEdges := by
  rw [c.maxMultEdges_eq_rootBranches]
  exact Multiset.le_sup (Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hb, h1, h2⟩))

/-- Every root branch `b ∈ c.rootBranches` attaining `c.maxVertices`, `c.maxSelfLoops`, and
`c.maxMultEdges` satisfies `b.1 ≤ c.maxRootMultEdges`. -/
theorem le_maxRootMultEdges_of_mem_rootBranches {c : IsoClass} {b : ℕ × IsoClass}
    (hb : b ∈ c.rootBranches) (h1 : b.2.vertexCount = c.maxVertices)
    (h2 : b.2.totalSelfLoops = c.maxSelfLoops) (h3 : b.2.totalMultEdges = c.maxMultEdges) :
    b.1 ≤ c.maxRootMultEdges := by
  rw [c.maxRootMultEdges_eq_rootBranches]
  exact Multiset.le_sup (Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hb, h1, h2, h3⟩))

/-- When `2 ≤ c.vertexCount`, there exists a root branch `b ∈ c.rootBranches` simultaneously
attaining `c.maxVertices`, `c.maxSelfLoops`, `c.maxMultEdges`, and `c.maxRootMultEdges`. -/
theorem exists_mem_rootBranches_eq_max_of_two_le_vertexCount {c : IsoClass}
    (h : 2 ≤ c.vertexCount) :
    ∃ b ∈ c.rootBranches, b.2.vertexCount = c.maxVertices ∧
      b.2.totalSelfLoops = c.maxSelfLoops ∧ b.2.totalMultEdges = c.maxMultEdges ∧
      b.1 = c.maxRootMultEdges := by
  classical
  obtain ⟨n, P, rfl⟩ := c.exists_rep; rw [vertexCount_toIsoClass] at h
  obtain ⟨v, hv, h1, h2, h3, h4⟩ := P.exists_adj_root_eq_max_of_two_le_vertexCount h
  refine ⟨P.branchPair v, ?_, by simpa using h1, by simpa using h2, by simpa using h3,
    by simpa using h4⟩
  rw [rootBranches_toIsoClass, rootBranches_def]
  exact Multiset.mem_map_of_mem _ (P.mem_rootNeighbors_iff.mpr hv)

end IsoClass
end RootBranchInvariants
end RootedTreeMultigraph
end Papers.arxiv_2510_22302
