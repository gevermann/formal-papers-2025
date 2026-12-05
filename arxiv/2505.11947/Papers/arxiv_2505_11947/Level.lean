module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2505_11947.Admissibility

/-!
# Blocks, Network Level, Smoothing Invariance, and Block Monotonicity

Blocks, 2-edge-connectivity, network level, block handshaking, base level, smoothing invariance,
and block monotonicity across support networks (`arXiv:2505.11947v1`).

## Source correspondence (`takatora-counting.tex`)
- Section 2 (line 158): `IsBridgelessConnected`, `IsBlock`, `TwoEdgeConn`, `blockOf`,
  `isBlock_iff_exists_induce_twoEdgeConn`, `blocksFinset`
- Section 3 (lines 417–430): `blockReticulationCount`, `level`, `baseLevel`, `IsLevelBased`,
  `baseLevel_le_baseTier`, `level_eq_zero_iff_isRootedTree`, `baseLevel_eq_zero_iff_isTreeBased`,
  `baseTier_eq_zero_iff_isTreeBased`, `IsSupportNetwork.quiverLevel_smoothQuiver_eq_level`,
  `IsSimpleSupportNetwork.level_smoothSimple_eq_level`
- Section 6 (lines 831–865) & Appendix A.3 (, lines 1023–1032):
  `IsSupportNetwork.blockReticulationCount_add_ncard_verts_eq_edgeCount_add_one`,
  `IsSupportNetwork.coe_blockReticulationCount_eq`, `twoEdgeConn_mono`,
  `level_mono_of_isSupportNetwork`, `exists_mem_minimalSupportNetworks_le`,
  `exists_mem_minimalSupportNetworks_level_eq_baseLevel`,
  `baseLevel_eq_sInf_minimalSupportNetworks`
-/

public section
namespace Papers.arxiv_2505_11947
open Digraph Finset Function Relation SimpleGraph

/-! ### 1. Blocks of a Digraph and 2-Edge-Connectivity -/
section Blocks
variable {V : Type*} {G G' : Digraph V} {H B B₁ B₂ : Subdigraph G}
/-- A subdigraph `H` of `G` is bridgeless and weakly connected. -/
def IsBridgelessConnected (G : Digraph V) (H : Subdigraph G) : Prop :=
  H.Connected ∧ ∀ e : Sym2 H.verts, ¬ H.toSimpleGraph.IsBridge e
lemma isBridgelessConnected_def (G : Digraph V) (H : Subdigraph G) : IsBridgelessConnected G H =
    (H.Connected ∧ ∀ e : Sym2 H.verts, ¬ H.toSimpleGraph.IsBridge e) := by rfl
@[simp, grind =] theorem isBridgelessConnected_iff : IsBridgelessConnected G H ↔
    H.Connected ∧ ∀ e : Sym2 H.verts, ¬ H.toSimpleGraph.IsBridge e := .rfl
/-- A block of a digraph `G` is a maximal connected subdigraph containing no bridge edge. -/
def IsBlock (G : Digraph V) (B : Subdigraph G) : Prop := Maximal (IsBridgelessConnected G) B
lemma isBlock_def (G : Digraph V) (B : Subdigraph G) :
    IsBlock G B = Maximal (IsBridgelessConnected G) B := by rfl
theorem isBlock_iff : IsBlock G B ↔ Maximal (IsBridgelessConnected G) B := .rfl
/-- 2-edge-connectivity in the inclusive underlying simple graph of `G`. -/
def TwoEdgeConn (G : Digraph V) (u v : V) : Prop :=
  ∀ e : Sym2 V, (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable u v
lemma twoEdgeConn_def (G : Digraph V) (u v : V) : TwoEdgeConn G u v =
    ∀ e : Sym2 V, (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable u v := by rfl
@[simp, grind =] theorem twoEdgeConn_iff {u v : V} : TwoEdgeConn G u v ↔
    ∀ e : Sym2 V, (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable u v := .rfl
@[refl] theorem TwoEdgeConn.refl (G : Digraph V) (u : V) : TwoEdgeConn G u u := fun _ ↦ .rfl
@[symm] theorem TwoEdgeConn.symm {u v : V} (h : TwoEdgeConn G u v) : TwoEdgeConn G v u :=
  fun e ↦ (h e).symm
@[trans] theorem TwoEdgeConn.trans {u v w : V} (h₁ : TwoEdgeConn G u v) (h₂ : TwoEdgeConn G v w) :
    TwoEdgeConn G u w := fun e ↦ (h₁ e).trans (h₂ e)
theorem equivalence_twoEdgeConn (G : Digraph V) : Equivalence (TwoEdgeConn G) :=
  ⟨TwoEdgeConn.refl G, TwoEdgeConn.symm, TwoEdgeConn.trans⟩
theorem TwoEdgeConn.reachable {u v : V} (h : TwoEdgeConn G u v) :
    G.toSimpleGraphInclusive.Reachable u v := (h s(u, u)).mono (deleteEdges_le _)
theorem twoEdgeConn_mono (hle : G ≤ G') {u v : V} (h : TwoEdgeConn G u v) : TwoEdgeConn G' u v :=
  fun e ↦ (h e).mono (deleteEdges_mono (toSimpleGraphInclusive_mono hle))
theorem IsBridgelessConnected.twoEdgeConn (hH : IsBridgelessConnected G H) {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) : TwoEdgeConn G u v := fun e ↦ by
  have hr := (Subdigraph.connected_iff.mp hH.1).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have hd : (H.toSimpleGraph.deleteEdges {e' | e'.map Subtype.val = e}).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩ := by
    by_cases h : ∃ e₀ : Sym2 H.verts, e₀.map Subtype.val = e
    · obtain ⟨e₀, rfl⟩ := h; refine (hr.reachable_deleteEdges_of_not_isBridge (hH.2 e₀)).mono
        (deleteEdges_anti fun e' (he' : e'.map _ = e₀.map _) ↦ ?_)
      induction e' using Sym2.ind; induction e₀ using Sym2.ind
      simpa [Sym2.eq_iff, Subtype.ext_iff] using he'
    · rw [show {e' : Sym2 H.verts | e'.map Subtype.val = e} = ∅ from
        Set.eq_empty_of_forall_notMem fun e' he' ↦ h ⟨e', he'⟩, deleteEdges_empty]; exact hr
  refine hd.map ⟨Subtype.val, fun {x y} hxy ↦
    deleteEdges_adj.mpr ⟨?_, (deleteEdges_adj.mp hxy).2⟩⟩
  have hadj := (Subdigraph.toSimpleGraph_adj H x y).mp (deleteEdges_adj.mp hxy).1
  exact ⟨fun heq ↦ hadj.1 (Subtype.ext heq), hadj.2.imp H.adj_sub H.adj_sub⟩
private lemma twoEdgeConn_of_adj_of_not_isBridge {a b : V}
    (hab : G.toSimpleGraphInclusive.Adj a b)
    (hnb : ¬ G.toSimpleGraphInclusive.IsBridge s(a, b)) : TwoEdgeConn G a b := fun e ↦ by
  rcases eq_or_ne e s(a, b) with rfl | hne
  exacts [isBridge_iff.not_left.mp hnb, (deleteEdges_adj.mpr ⟨hab, hne.symm⟩).reachable]
private lemma twoEdgeConn_of_mem_support_of_isTrail {u v z : V}
    {w : G.toSimpleGraphInclusive.Walk u v} (hw : w.IsTrail) (huv : TwoEdgeConn G u v)
    (hz : z ∈ w.support) : TwoEdgeConn G u z := by
  have hnb : ∀ e ∈ w.edges, ¬ G.toSimpleGraphInclusive.IsBridge e := fun e he hb ↦ by
    induction e using Sym2.ind with | _ a b =>
    let D := G.toSimpleGraphInclusive.deleteEdges {s(a, b)}
    have hnab := isBridge_iff.mp hb; have hev := huv s(a, b)
    by_cases hub : D.Reachable u b
    · have hua : ¬ D.Reachable u a := fun h ↦ hnab (h.symm.trans hub)
      have hs : s(b, a) = s(a, b) := Sym2.eq_swap
      exact hw.notMem_edges_of_not_reachable (hs ▸ hua) (hs ▸ fun h ↦ hua (hev.trans h)) (hs ▸ he)
    · exact hw.notMem_edges_of_not_reachable hub (fun h ↦ hub (hev.trans h)) he
  clear hw huv; induction w with
  | nil => rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ .refl _ _
  | @cons a b _ hadj _ ih =>
    have hab := twoEdgeConn_of_adj_of_not_isBridge hadj (hnb s(a, b) (by simp))
    rw [Walk.support_cons, List.mem_cons] at hz; exact hz.elim (fun h ↦ h ▸ .refl _ _) fun hz' ↦
      hab.trans (ih hz' fun e he ↦ hnb e (by simp [he]))
theorem isBridgelessConnected_induce_twoEdgeConn (G : Digraph V) (x : V) :
    IsBridgelessConnected G (Subdigraph.induce G {w : V | TwoEdgeConn G x w}) := by
  set C : Set V := {w : V | TwoEdgeConn G x w}; set HC := Subdigraph.induce G C
  have hlift : ∀ {S : Set (Sym2 V)} {a b : V}
      (p : (G.toSimpleGraphInclusive.deleteEdges S).Walk a b) (_ : ∀ z ∈ p.support, z ∈ C)
      {u v : HC.verts}, u.1 = a → v.1 = b →
      (HC.toSimpleGraph.deleteEdges {e | Sym2.map Subtype.val e ∈ S}).Reachable u v := by
    intro S a b p hm u v hu hv; induction p generalizing u with
    | nil => exact Subtype.ext (hu.trans hv.symm) ▸ .rfl
    | @cons _ y' _ ha p' ih =>
      have hy : y' ∈ HC.verts :=
        (Subdigraph.verts_induce G C).symm ▸ hm y' (by simp [p'.start_mem_support])
      refine (Adj.reachable (v := ⟨y', hy⟩) ?_).trans (ih (fun z hz ↦ hm z (by simp [hz])) rfl hv)
      rw [deleteEdges_adj] at ha ⊢; rw [Subdigraph.toSimpleGraph_induce_adj, hu]
      exact ⟨ha.1, fun hs ↦ ha.2 (by simpa [hu] using hs)⟩
  have hmemC : ∀ u : HC.verts, TwoEdgeConn G x u.1 := by
    rintro ⟨_, hu⟩; rwa [Subdigraph.verts_induce] at hu
  have hreach : ∀ (u v : HC.verts) (e : Sym2 V),
      (HC.toSimpleGraph.deleteEdges {e' | Sym2.map Subtype.val e' ∈ ({e} : Set _)}).Reachable
        u v := fun u v e ↦ by
    have huv := (hmemC u).symm.trans (hmemC v); obtain ⟨q, hq⟩ := (huv e).exists_isPath
    let q' : G.toSimpleGraphInclusive.Walk u.1 v.1 := q.map (.ofLE (deleteEdges_le _))
    have hqs : q'.support = q.support := by simp [q', Walk.support_map]
    exact hlift q (fun z hz ↦ (hmemC u).trans (twoEdgeConn_of_mem_support_of_isTrail
      (Walk.IsPath.mk' (hqs ▸ hq.support_nodup)).isTrail huv (hqs ▸ hz))) rfl rfl
  refine ⟨Subdigraph.connected_iff.mpr
    { preconnected := fun u v ↦ (hreach u v s(u.1, u.1)).mono (deleteEdges_le _)
      nonempty := ⟨⟨x, (Subdigraph.verts_induce G C).symm ▸ TwoEdgeConn.refl G x⟩⟩ }, ?_⟩
  intro e₀; induction e₀ using Sym2.ind with | _ u v =>
  rw [isBridge_iff, Classical.not_not]
  refine (hreach u v s(u.1, v.1)).mono (deleteEdges_anti fun e he ↦ ?_)
  rw [Set.mem_singleton_iff] at he; subst he; simp
/-- The block of `G` containing vertex `x`, induced on its `TwoEdgeConn G`-equivalence class. -/
def blockOf (G : Digraph V) (x : V) : Subdigraph G := Subdigraph.induce G {w | TwoEdgeConn G x w}
lemma blockOf_def (G : Digraph V) (x : V) :
    blockOf G x = Subdigraph.induce G {w : V | TwoEdgeConn G x w} := by rfl
@[simp] theorem verts_blockOf (G : Digraph V) (x : V) :
    (blockOf G x).verts = {w : V | TwoEdgeConn G x w} := Subdigraph.verts_induce G _
@[grind =] theorem mem_verts_blockOf_iff {x w : V} :
    w ∈ (blockOf G x).verts ↔ TwoEdgeConn G x w := by rw [verts_blockOf]; rfl
theorem self_mem_verts_blockOf (G : Digraph V) (x : V) : x ∈ (blockOf G x).verts :=
  mem_verts_blockOf_iff.mpr (TwoEdgeConn.refl G x)
@[simp, grind =] theorem adj_blockOf_iff {x u v : V} :
    (blockOf G x).adj u v ↔ TwoEdgeConn G x u ∧ TwoEdgeConn G x v ∧ G.Adj u v :=
  Subdigraph.adj_induce G _ u v
theorem isBlock_blockOf (G : Digraph V) (x : V) : IsBlock G (blockOf G x) :=
  ⟨isBridgelessConnected_induce_twoEdgeConn G x, fun H hH hle ↦ H.le_induce_verts.trans
    (Subdigraph.induce_mono fun _ hw ↦ hH.twoEdgeConn (hle.1 (self_mem_verts_blockOf G x)) hw)⟩
theorem isBlock_iff_exists_induce_twoEdgeConn :
    IsBlock G B ↔ ∃ x : V, B = Subdigraph.induce G {w : V | TwoEdgeConn G x w} := by
  refine ⟨fun hB ↦ ?_, fun ⟨x, h⟩ ↦ h ▸ isBlock_blockOf G x⟩
  obtain ⟨⟨x, hx⟩⟩ := (Subdigraph.connected_iff.mp hB.prop.1).nonempty
  exact ⟨x, hB.eq_of_le (isBridgelessConnected_induce_twoEdgeConn G x)
    (B.le_induce_verts.trans (Subdigraph.induce_mono fun _ hw ↦ hB.prop.twoEdgeConn hx hw))⟩
theorem blockOf_eq_iff {x y : V} : blockOf G x = blockOf G y ↔ TwoEdgeConn G x y := by
  refine ⟨fun h ↦ mem_verts_blockOf_iff.mp (h.symm ▸ self_mem_verts_blockOf G y), fun hxy ↦ ?_⟩
  rw [blockOf_def, blockOf_def]; congr 1; ext; exact ⟨hxy.symm.trans, hxy.trans⟩
theorem IsBlock.eq_blockOf (hB : IsBlock G B) {x : V} (hx : x ∈ B.verts) : B = blockOf G x := by
  obtain ⟨y, rfl⟩ := isBlock_iff_exists_induce_twoEdgeConn.mp hB
  rw [← blockOf_def] at hx ⊢; exact blockOf_eq_iff.mpr (mem_verts_blockOf_iff.mp hx)
theorem IsBlock.induce_verts (hB : IsBlock G B) : Subdigraph.induce G B.verts = B := by
  obtain ⟨x, rfl⟩ := isBlock_iff_exists_induce_twoEdgeConn.mp hB; rw [Subdigraph.verts_induce]
theorem IsBlock.eq_of_le (h₁ : IsBlock G B₁) (h₂ : IsBlock G B₂) (hle : B₁ ≤ B₂) : B₁ = B₂ :=
  Maximal.eq_of_le h₁ h₂.prop hle
theorem IsBlock.disjoint_verts_of_ne (h₁ : IsBlock G B₁) (h₂ : IsBlock G B₂) (hne : B₁ ≠ B₂) :
    Disjoint B₁.verts B₂.verts :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne ((h₁.eq_blockOf hx₁).trans (h₂.eq_blockOf hx₂).symm)
theorem IsBlock.exists_isBlock_of_le (hle : G ≤ G') (hB : IsBlock G B) :
    ∃ B' : Subdigraph G', IsBlock G' B' ∧ B.verts ⊆ B'.verts ∧ ∀ u v, B.adj u v → B'.adj u v := by
  obtain ⟨x, rfl⟩ := isBlock_iff_exists_induce_twoEdgeConn.mp hB
  refine ⟨blockOf G' x, isBlock_blockOf G' x, fun w hw ↦ ?_, fun u v hadj ↦ ?_⟩
  · rw [Subdigraph.verts_induce] at hw; exact mem_verts_blockOf_iff.mpr (twoEdgeConn_mono hle hw)
  · obtain ⟨hu, hv, huv⟩ := (Subdigraph.adj_induce G _ u v).mp hadj
    exact adj_blockOf_iff.mpr ⟨twoEdgeConn_mono hle hu, twoEdgeConn_mono hle hv, hle huv⟩
private lemma reflTransGen_deleteEdges_or_mem (hacyc : G.IsAcyclic) {x y : V}
    (hxy : ReflTransGen G.Adj x y) (e : Sym2 V) :
    (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable x y ∨
      ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ ReflTransGen G.Adj x u ∧ ReflTransGen G.Adj v y := by
  induction hxy with
  | refl => exact .inl .rfl
  | @tail a b hab hbc ih =>
    rcases ih with hr | ⟨u, v, he, huv, hxu, hva⟩
    · by_cases he : s(a, b) = e
      · exact .inr ⟨a, b, he.symm, hbc, hab, .refl⟩
      · exact .inl (hr.trans (Adj.reachable (deleteEdges_adj.mpr
          ⟨⟨by rintro rfl; exact hacyc a (.single hbc), .inl hbc⟩, he⟩)))
    · exact .inr ⟨u, v, he, huv, hxu, hva.tail hbc⟩
theorem IsBlock.mem_verts_of_reflTransGen (hacyc : G.IsAcyclic) (hB : IsBlock G B) {x z y : V}
    (hx : x ∈ B.verts) (hy : y ∈ B.verts) (hxz : ReflTransGen G.Adj x z)
    (hzy : ReflTransGen G.Adj z y) : z ∈ B.verts := by
  rw [hB.eq_blockOf hx, mem_verts_blockOf_iff]; intro e
  rcases reflTransGen_deleteEdges_or_mem hacyc hxz e with hrxz | ⟨u₁, v₁, he₁, h₁, _, hv₁z⟩
  · exact hrxz
  · rcases reflTransGen_deleteEdges_or_mem hacyc hzy e with hrzy | ⟨u₂, v₂, he₂, h₂, hzu₂, _⟩
    · exact (hB.prop.twoEdgeConn hx hy e).trans hrzy.symm
    · rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hacyc v₁ (TransGen.tail' (hv₁z.trans hzu₂) h₁)).elim,
        (hacyc u₁ (.tail (.single h₁) h₂)).elim]
private lemma reachable_deleteEdges_of_reflTransGen {v x z : V} {e : Sym2 V} (hacyc : G.IsAcyclic)
    (hve : v ∈ e) (hxz : ReflTransGen G.Adj x z) (hnv : ¬ ReflTransGen G.Adj v z) :
    (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable x z := by
  rcases reflTransGen_deleteEdges_or_mem hacyc hxz e with hr | ⟨a, b, rfl, hab, _, hbz⟩
  · exact hr
  · rcases Sym2.mem_iff.mp hve with rfl | rfl
    exacts [(hnv (.head hab hbz)).elim, (hnv hbz).elim]
private lemma IsBlock.spanningCoe_adj_iff (hB : IsBlock G B) {u v : V} :
    B.spanningCoe.Adj u v ↔ u ∈ B.verts ∧ v ∈ B.verts ∧ G.Adj u v := by
  rw [Subdigraph.spanningCoe_adj, ← hB.induce_verts, Subdigraph.adj_induce,
    Subdigraph.verts_induce]
private lemma mem_verts_of_adj_not_isBridge (hacyc : G.IsAcyclic) (hB : IsBlock G B) {a b : V}
    (hab : G.Adj a b) (hbB : b ∈ B.verts) (hnb : ¬ G.toSimpleGraphInclusive.IsBridge s(a, b)) :
    a ∈ B.verts := by
  rw [hB.eq_blockOf hbB, mem_verts_blockOf_iff]; exact (twoEdgeConn_of_adj_of_not_isBridge
    ⟨by rintro rfl; exact hacyc _ (.single hab), .inl hab⟩ hnb).symm
/-- The `Finset` of all blocks of a finite digraph `G`. -/
noncomputable def blocksFinset [Fintype V] (G : Digraph V) : Finset (Subdigraph G) := by
  classical exact Finset.univ.image (blockOf G)
@[simp, grind =] theorem mem_blocksFinset_iff [Fintype V] : B ∈ blocksFinset G ↔ IsBlock G B := by
  classical simp only [blocksFinset, Finset.mem_image, Finset.mem_univ, true_and]
  rw [isBlock_iff_exists_induce_twoEdgeConn]; exact exists_congr fun _ ↦ eq_comm
theorem blocksFinset_nonempty [Fintype V] [Nonempty V] (G : Digraph V) :
    (blocksFinset G).Nonempty :=
  let ⟨x⟩ := ‹Nonempty V›; ⟨blockOf G x, mem_blocksFinset_iff.mpr (isBlock_blockOf G x)⟩
theorem pairwiseDisjoint_verts_blocksFinset [Fintype V] (G : Digraph V) :
    (blocksFinset G : Set (Subdigraph G)).PairwiseDisjoint Subdigraph.verts := fun _ h₁ _ h₂ hne ↦
  (mem_blocksFinset_iff.mp h₁).disjoint_verts_of_ne (mem_blocksFinset_iff.mp h₂) hne
theorem biUnion_verts_blocksFinset [Fintype V] (G : Digraph V) :
    ⋃ B ∈ blocksFinset G, B.verts = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
  Set.mem_iUnion₂.mpr ⟨blockOf G v, mem_blocksFinset_iff.mpr (isBlock_blockOf G v),
    self_mem_verts_blockOf G v⟩
end Blocks

/-! ### 2. Network Level, Block Handshaking, and Base Level -/
section LevelAndHandshaking
variable {V : Type*} [Fintype V] {N G : Digraph V} {B : Subdigraph G}
/-- The number of reticulations of `G` whose vertices lie in a subdigraph `B`. -/
noncomputable def blockReticulationCount (G : Digraph V) (B : Subdigraph G) : ℕ :=
  (@Finset.filter V (fun v ↦ v ∈ B.verts ∧ IsReticulation G v) (Classical.decPred _)
    Finset.univ).card
lemma blockReticulationCount_def (G : Digraph V) (B : Subdigraph G) : blockReticulationCount G B =
    (@Finset.filter V (fun v ↦ v ∈ B.verts ∧ IsReticulation G v) (Classical.decPred _)
      Finset.univ).card := by rfl
theorem blockReticulationCount_eq_ncard (G : Digraph V) (B : Subdigraph G) :
    blockReticulationCount G B = {v : V | v ∈ B.verts ∧ IsReticulation G v}.ncard := by
  classical rw [blockReticulationCount_def, ← Set.ncard_coe_finset]; congr 1; ext; simp
/-- The level of a finite digraph `G` (`0` if `V` is empty). -/
noncomputable def level (G : Digraph V) : ℕ := (blocksFinset G).sup (blockReticulationCount G)
lemma level_def (G : Digraph V) :
    level G = (blocksFinset G).sup (blockReticulationCount G) := by rfl
theorem level_eq_sup_univ_blockOf (G : Digraph V) :
    level G = Finset.univ.sup (fun x : V ↦ blockReticulationCount G (blockOf G x)) := by
  classical rw [level_def, blocksFinset, Finset.sup_image]; rfl
theorem IsBlock.blockReticulationCount_le_level (hB : IsBlock G B) :
    blockReticulationCount G B ≤ level G := Finset.le_sup (mem_blocksFinset_iff.mpr hB)
theorem blockReticulationCount_le_reticulationCount (G : Digraph V) (B : Subdigraph G) :
    blockReticulationCount G B ≤ reticulationCount G := by
  classical rw [blockReticulationCount_eq_ncard, reticulationCount_def, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun _ h ↦ by simpa [mem_reticulationFinset_iff] using h.2)
    (Set.toFinite _)
theorem level_le_reticulationCount (G : Digraph V) : level G ≤ reticulationCount G :=
  Finset.sup_le fun B _ ↦ blockReticulationCount_le_reticulationCount G B
theorem exists_block_eq_level [Nonempty V] (G : Digraph V) :
    ∃ B ∈ blocksFinset G, blockReticulationCount G B = level G :=
  let ⟨B, hB, hsup⟩ := Finset.exists_mem_eq_sup (blocksFinset G) (blocksFinset_nonempty G)
    (blockReticulationCount G); ⟨B, hB, hsup.symm⟩
theorem level_eq_sSup_image (G : Digraph V) :
    level G = sSup (blockReticulationCount G '' (blocksFinset G : Set (Subdigraph G))) := by
  by_cases hne : Nonempty V
  · obtain ⟨B, hB, heq⟩ := exists_block_eq_level G
    have hgt : IsGreatest (blockReticulationCount G '' (blocksFinset G : Set (Subdigraph G)))
        (level G) := ⟨⟨B, hB, heq⟩, fun _ ⟨_, hB', h⟩ ↦
      h ▸ (mem_blocksFinset_iff.mp hB').blockReticulationCount_le_level⟩
    exact hgt.csSup_eq.symm
  · have hempty : blocksFinset G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun B hB ↦
      let ⟨⟨x, _⟩⟩ := (Subdigraph.connected_iff.mp (mem_blocksFinset_iff.mp hB).prop.1).nonempty
      (hne ⟨x⟩).elim
    simp [level_def, hempty]
theorem level_eq_zero_iff_reticulationCount_eq_zero (G : Digraph V) :
    level G = 0 ↔ reticulationCount G = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ Nat.eq_zero_of_le_zero ((level_le_reticulationCount G).trans_eq h)⟩
  rw [reticulationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro v hv
  have hpos : 0 < blockReticulationCount G (blockOf G v) := (blockReticulationCount_eq_ncard G
    (blockOf G v)).symm ▸ (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨v, self_mem_verts_blockOf G v, mem_reticulationFinset_iff.mp hv⟩
  have := (isBlock_blockOf G v).blockReticulationCount_le_level; omega
private lemma root_reflTransGen (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) (v : V) : ReflTransGen G.Adj hN.root v :=
  reflTransGen_of_unique_inDegree_zero hG.isAcyclic (fun _ ↦ (hG.inDegree_eq_zero_iff hN).mp) v
theorem IsSupportNetwork.isReticulation_iff_inDegree_eq_two
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G) {v : V} :
    IsReticulation G v ↔ G.inDegree v = 2 := by
  obtain ⟨_, hin0, _, _, hleaf_in, hint⟩ := hN.isSupportNetwork_iff_degrees.mp hG
  refine ⟨fun h ↦ (isReticulation_iff.mp h).1, fun h2 ↦ isReticulation_iff.mpr ⟨h2, ?_⟩⟩
  have hmem := hint v (fun hx ↦ by rw [hleaf_in v hx] at h2; omega)
    (fun heq ↦ by rw [heq, hin0] at h2; omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
theorem IsSupportNetwork.not_isBridge_of_adj_of_ne (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) {u₁ u₂ v : V} (hu₁ : G.Adj u₁ v) (hu₂ : G.Adj u₂ v)
    (hne : u₁ ≠ u₂) : ¬ G.toSimpleGraphInclusive.IsBridge s(u₁, v) := by
  rw [isBridge_iff, Classical.not_not]
  have hr₁ := reachable_deleteEdges_of_reflTransGen hG.isAcyclic (Sym2.mem_mk_right u₁ v)
    (root_reflTransGen hN hG u₁) (fun h ↦ hG.isAcyclic v (TransGen.tail' h hu₁))
  have hr₂ := reachable_deleteEdges_of_reflTransGen hG.isAcyclic (Sym2.mem_mk_right u₁ v)
    (root_reflTransGen hN hG u₂) (fun h ↦ hG.isAcyclic v (TransGen.tail' h hu₂))
  have hu₂v : u₂ ≠ v := by rintro rfl; exact hG.isAcyclic _ (.single hu₂)
  exact hr₁.symm.trans (hr₂.trans (Adj.reachable (deleteEdges_adj.mpr ⟨⟨hu₂v, .inl hu₂⟩, fun heq ↦
    (Sym2.eq_iff.mp heq).elim (fun h ↦ hne h.1.symm) fun h ↦ hu₂v h.1⟩)))
theorem IsSupportNetwork.inDegree_spanningCoe_eq_two_iff
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G) (hB : IsBlock G B)
    {v : V} : B.spanningCoe.inDegree v = 2 ↔ v ∈ B.verts ∧ IsReticulation G v := by
  have hle := inDegree_mono B.spanningCoe_le v
  constructor
  · intro h2; obtain ⟨u, huv⟩ := inDegree_pos_iff.mp (by omega : 0 < B.spanningCoe.inDegree v)
    have := (inDegree_mono hG.le v).trans (hN.inDegree_le_two v)
    exact ⟨(hB.spanningCoe_adj_iff.mp huv).2.1,
      (hG.isReticulation_iff_inDegree_eq_two hN).mpr (by omega)⟩
  · rintro ⟨hvB, hret⟩; have hG2 : G.inDegree v = 2 := (isReticulation_iff.mp hret).1
    obtain ⟨u₁, u₂, hne, heq⟩ := (Set.ncard_eq_two (s := G.inNeighborSet v)).mp
      (inDegree_def G v ▸ hG2)
    have hu₁ : G.Adj u₁ v := by change u₁ ∈ G.inNeighborSet v; rw [heq]; exact .inl rfl
    have hu₂ : G.Adj u₂ v := by change u₂ ∈ G.inNeighborSet v; rw [heq]; exact .inr rfl
    have hmem : ∀ {a b}, G.Adj a v → G.Adj b v → a ≠ b → B.spanningCoe.Adj a v :=
      fun ha hb hab ↦ hB.spanningCoe_adj_iff.mpr ⟨mem_verts_of_adj_not_isBridge hG.isAcyclic hB
        ha hvB (hG.not_isBridge_of_adj_of_ne hN ha hb hab), hvB, ha⟩
    have hge := Set.ncard_le_ncard (s := {u₁, u₂}) (t := B.spanningCoe.inNeighborSet v)
      (by rintro z (rfl | rfl); exacts [hmem hu₁ hu₂ hne, hmem hu₂ hu₁ hne.symm]) (Set.toFinite _)
    rw [Set.ncard_pair hne, ← inDegree_def] at hge; omega
theorem IsSupportNetwork.existsUnique_inDegree_spanningCoe_eq_zero
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G) (hB : IsBlock G B) :
    ∃! s : V, s ∈ B.verts ∧ B.spanningCoe.inDegree s = 0 := by
  have : IsTrans V (TransGen G.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen G.Adj) := ⟨hG.isAcyclic⟩
  have hex : ∀ x ∈ B.verts, ∃ s ∈ B.verts, B.spanningCoe.inDegree s = 0 := fun x ↦ by
    induction x using (Finite.wellFounded_of_trans_of_irrefl (TransGen G.Adj)).induction with
    | h y ih =>
      intro hyB; by_cases hy0 : B.spanningCoe.inDegree y = 0
      · exact ⟨y, hyB, hy0⟩
      · obtain ⟨u, huy⟩ := inDegree_pos_iff.mp (Nat.pos_of_ne_zero hy0)
        have h := hB.spanningCoe_adj_iff.mp huy; exact ih u (.single h.2.2) h.1
  have hno2 : ∀ {s₁ s₂ : V}, s₁ ∈ B.verts → s₂ ∈ B.verts → B.spanningCoe.inDegree s₁ = 0 →
      B.spanningCoe.inDegree s₂ = 0 → s₁ ≠ s₂ → s₁ ≠ hN.root → False :=
    fun {s₁ s₂} hs₁B hs₂B hs₁0 hs₂0 hne hs₁ρ ↦ by
      obtain ⟨p₁, hp₁⟩ := inDegree_pos_iff.mp
        (Nat.pos_of_ne_zero (mt (hG.inDegree_eq_zero_iff hN).mp hs₁ρ))
      have hb : G.toSimpleGraphInclusive.IsBridge s(p₁, s₁) := by_contra fun hnb ↦ by
        have hp₁B := mem_verts_of_adj_not_isBridge hG.isAcyclic hB hp₁ hs₁B hnb
        have := inDegree_pos_iff.mpr ⟨p₁, hB.spanningCoe_adj_iff.mpr ⟨hp₁B, hs₁B, hp₁⟩⟩; omega
      have hns₁s₂ : ¬ ReflTransGen G.Adj s₁ s₂ := fun h ↦ by
        cases h with
        | refl => exact hne rfl
        | @tail z _ hs₁z hzs₂ =>
          have hzB := hB.mem_verts_of_reflTransGen hG.isAcyclic hs₁B hs₂B hs₁z (.single hzs₂)
          have := inDegree_pos_iff.mpr ⟨z, hB.spanningCoe_adj_iff.mpr ⟨hzB, hs₂B, hzs₂⟩⟩; omega
      exact isBridge_iff.mp hb ((reachable_deleteEdges_of_reflTransGen hG.isAcyclic
        (Sym2.mem_mk_right p₁ s₁) (root_reflTransGen hN hG p₁)
        (fun h ↦ hG.isAcyclic s₁ (TransGen.tail' h hp₁))).symm.trans
        ((reachable_deleteEdges_of_reflTransGen hG.isAcyclic (Sym2.mem_mk_right p₁ s₁)
          (root_reflTransGen hN hG s₂) hns₁s₂).trans (hB.prop.twoEdgeConn hs₂B hs₁B _)))
  obtain ⟨⟨x₀, hx₀⟩⟩ := (Subdigraph.connected_iff.mp hB.prop.1).nonempty
  obtain ⟨s, hsB, hs0⟩ := hex x₀ hx₀
  refine ⟨s, ⟨hsB, hs0⟩, fun s' ⟨hs'B, hs'0⟩ ↦ by_contra fun hne ↦ ?_⟩
  by_cases hs'ρ : s' = hN.root
  exacts [hno2 hsB hs'B hs0 hs'0 (Ne.symm hne) (hs'ρ ▸ Ne.symm hne),
    hno2 hs'B hsB hs'0 hs0 hne hs'ρ]
theorem IsSupportNetwork.blockReticulationCount_add_ncard_verts_eq_edgeCount_add_one
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G) (hB : IsBlock G B) :
    blockReticulationCount G B + B.verts.ncard = B.edgeCount + 1 := by
  classical
  obtain ⟨s, ⟨hsB, hs0⟩, hs_uniq⟩ := hG.existsUnique_inDegree_spanningCoe_eq_zero hN hB
  have hsum : ∑ v : V, (B.spanningCoe.inDegree v + if v = s then 1 else 0) =
      ∑ v : V, ((if v ∈ B.verts then 1 else 0) +
        if B.spanningCoe.inDegree v = 2 then 1 else 0) := Finset.sum_congr rfl fun v _ ↦ by
    by_cases hvB : v ∈ B.verts
    · rcases eq_or_ne v s with rfl | hvs
      · simp [hs0, hvB]
      · have hne0 : B.spanningCoe.inDegree v ≠ 0 := fun h0 ↦ hvs (hs_uniq v ⟨hvB, h0⟩)
        have := (inDegree_mono B.spanningCoe_le v).trans
          ((inDegree_mono hG.le v).trans (hN.inDegree_le_two v))
        rcases (by omega : B.spanningCoe.inDegree v = 1 ∨ B.spanningCoe.inDegree v = 2) with h | h
          <;> simp [hvs, hvB, h]
    · have h0 : B.spanningCoe.inDegree v = 0 := by
        by_contra hne0; obtain ⟨u, huv⟩ := inDegree_pos_iff.mp (Nat.pos_of_ne_zero hne0)
        exact hvB (hB.spanningCoe_adj_iff.mp huv).2.1
      simp [hvB, show v ≠ s from fun h ↦ hvB (h ▸ hsB), h0]
  have hs1 : (∑ v : V, if v = s then 1 else 0) = 1 := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_inDegree_eq_arcCount,
    B.arcCount_spanningCoe, hs1, ← Finset.card_filter, ← Finset.card_filter] at hsum
  have hvc : (Finset.univ.filter (· ∈ B.verts)).card = B.verts.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  have hrc : (Finset.univ.filter (fun v ↦ B.spanningCoe.inDegree v = 2)).card =
      blockReticulationCount G B := by
    rw [blockReticulationCount_def]; congr 1; ext v
    simp [hG.inDegree_spanningCoe_eq_two_iff hN hB]
  omega
theorem IsSupportNetwork.coe_blockReticulationCount_eq (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) (hB : IsBlock G B) :
    (blockReticulationCount G B : ℤ) = (B.edgeCount : ℤ) - B.verts.ncard + 1 := by
  have := hG.blockReticulationCount_add_ncard_verts_eq_edgeCount_add_one hN hB; omega
/-- The base level of a phylogenetic network `N`. -/
noncomputable def baseLevel (N : Digraph V) : ℕ :=
  sInf (level '' (supportNetworks N : Set (Digraph V)))
lemma baseLevel_def (N : Digraph V) :
    baseLevel N = sInf (level '' (supportNetworks N : Set (Digraph V))) := by rfl
/-- A network `N` is level-`k`-based if its base level equals `k`. -/
def IsLevelBased (N : Digraph V) (k : ℕ) : Prop := baseLevel N = k
lemma isLevelBased_def (N : Digraph V) (k : ℕ) : IsLevelBased N k = (baseLevel N = k) := by rfl
@[simp, grind =] theorem isLevelBased_iff {k : ℕ} : IsLevelBased N k ↔ baseLevel N = k := .rfl
theorem baseLevel_le_level_of_isSupportNetwork (hG : IsSupportNetwork N G) :
    baseLevel N ≤ level G := Nat.sInf_le ⟨G, mem_supportNetworks_iff.mpr hG, rfl⟩
theorem exists_mem_supportNetworks_level_eq_baseLevel (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ∃ G ∈ supportNetworks N, level G = baseLevel N :=
  let ⟨G₀, hG₀⟩ := hN.supportNetworks_nonempty
  Nat.sInf_mem (s := level '' (supportNetworks N : Set (Digraph V))) ⟨_, G₀, hG₀, rfl⟩
private lemma exists_mem_supportNetworks_eq_baseTier (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ∃ G ∈ supportNetworks N, reticulationCount G = baseTier N :=
  let ⟨G₀, hG₀⟩ := hN.supportNetworks_nonempty; baseTier_def N ▸ Nat.sInf_mem
    (s := reticulationCount '' (supportNetworks N : Set (Digraph V))) ⟨_, G₀, hG₀, rfl⟩
theorem baseLevel_le_baseTier (hN : IsRootedBinaryPhylogeneticNetwork N) :
    baseLevel N ≤ baseTier N :=
  let ⟨G, hG, heq⟩ := exists_mem_supportNetworks_eq_baseTier hN
  (baseLevel_le_level_of_isSupportNetwork (mem_supportNetworks_iff.mp hG)).trans
    ((level_le_reticulationCount G).trans_eq heq)
theorem level_eq_zero_iff_isRootedTree (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) : level G = 0 ↔ G.IsRootedTree := by
  rw [level_eq_zero_iff_reticulationCount_eq_zero]; refine ⟨fun h0 ↦ ?_, fun hRT ↦ ?_⟩
  · refine (isRootedTree_iff_isAcyclic_and_existsUnique_inDegree_zero.mpr
      ⟨hG.isAcyclic, ⟨hN.root, (hG.inDegree_eq_zero_iff hN).mpr rfl,
        fun _ ↦ (hG.inDegree_eq_zero_iff hN).mp⟩, fun v ↦ ?_⟩).2
    have hne2 : G.inDegree v ≠ 2 := fun h2 ↦ Finset.notMem_empty v
      (Finset.card_eq_zero.mp (reticulationCount_def G ▸ h0) ▸
        mem_reticulationFinset_iff.mpr ((hG.isReticulation_iff_inDegree_eq_two hN).mpr h2))
    have := (inDegree_mono hG.le v).trans (hN.inDegree_le_two v); omega
  · have := hG.reticulationCount_add_card_eq_arcCount_add_one hN
    have := hRT.arcCount_add_one_eq_card; omega
private lemma isSupportTree_of_isSupportNetwork_of_isRootedTree
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G)
    (hRT : G.IsRootedTree) : IsSupportTree N G := by
  have hAA := isAAdmissible_iff.mp (hG.isAAdmissible_arcSet hN)
  have hT := ((hN.isSupportTree_edgeInduce_iff (fun _ he ↦ hG.le he)).mpr (isAdmissible_iff.mpr
    ⟨hAA.1, hAA.2.1, hAA.2.2.1, fun u₁ u₂ v h₁ h₂ hne ↦ (hAA.2.2.2 u₁ u₂ v h₁ h₂ hne).elim
      (fun hL ↦ .inl ⟨hL, fun hR ↦ hne (hRT.isRootedForest.eq_of_adj_right hL hR)⟩)
      (fun hR ↦ .inr ⟨hR, fun hL ↦ hne (hRT.isRootedForest.eq_of_adj_right hL hR)⟩)⟩)).2
  rwa [spanningCoe_edgeInduce_arcSet_of_le hG.le] at hT
theorem baseTier_eq_zero_iff_isTreeBased (hN : IsRootedBinaryPhylogeneticNetwork N) :
    baseTier N = 0 ↔ IsTreeBased N := by
  refine ⟨fun h0 ↦ ?_, fun hTB ↦ ?_⟩
  · obtain ⟨G, hGm, hret⟩ := exists_mem_supportNetworks_eq_baseTier hN
    have hG := mem_supportNetworks_iff.mp hGm
    exact isTreeBased_iff.mpr ⟨G, isSupportTree_of_isSupportNetwork_of_isRootedTree hN hG
      ((level_eq_zero_iff_isRootedTree hN hG).mp
        ((level_eq_zero_iff_reticulationCount_eq_zero G).mpr (hret.trans h0)))⟩
  · obtain ⟨T, hTm⟩ := hN.minimumSupportNetworks_nonempty
    have hTs := mem_supportNetworks_iff.mp (minimumSupportNetworks_subset_supportNetworks N hTm)
    have hT := mem_supportTrees_iff.mp (hN.minimumSupportNetworks_eq_supportTrees hTB ▸ hTm)
    have hle : baseTier N ≤ reticulationCount T :=
      baseTier_def N ▸ Nat.sInf_le ⟨T, mem_supportNetworks_iff.mpr hTs, rfl⟩
    exact Nat.eq_zero_of_le_zero (hle.trans_eq ((level_eq_zero_iff_reticulationCount_eq_zero T).mp
      ((level_eq_zero_iff_isRootedTree hN hTs).mpr hT.isRootedTree)))
theorem baseLevel_eq_zero_iff_isTreeBased (hN : IsRootedBinaryPhylogeneticNetwork N) :
    baseLevel N = 0 ↔ IsTreeBased N := by
  refine ⟨fun h0 ↦ ?_, fun hTB ↦ Nat.eq_zero_of_le_zero
    ((baseLevel_le_baseTier hN).trans_eq ((baseTier_eq_zero_iff_isTreeBased hN).mpr hTB))⟩
  obtain ⟨G, hGm, hlev⟩ := exists_mem_supportNetworks_level_eq_baseLevel hN
  have hG := mem_supportNetworks_iff.mp hGm
  exact isTreeBased_iff.mpr ⟨G, isSupportTree_of_isSupportNetwork_of_isRootedTree hN hG
    ((level_eq_zero_iff_isRootedTree hN hG).mp (hlev.trans h0))⟩
end LevelAndHandshaking

/-! ### 3. Smoothing Invariance of Network Level -/
section SmoothingInvariance
/-- The inclusive underlying simple graph of a quiver `Q` on `W`. -/
def quiverUnderlyingGraph {W : Type*} (Q : Quiver W) : SimpleGraph W where
  Adj x y := x ≠ y ∧ (Nonempty (Q.Hom x y) ∨ Nonempty (Q.Hom y x))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- The underlying simple graph of `Q` after deleting a single directed arrow `a`. -/
def quiverDeleteArrowGraph {W : Type*} (Q : Quiver W) (a : Σ u w : W, Q.Hom u w) :
    SimpleGraph W where
  Adj x y := x ≠ y ∧ ((∃ f : Q.Hom x y, (⟨x, y, f⟩ : Σ u w : W, Q.Hom u w) ≠ a) ∨
    (∃ f : Q.Hom y x, (⟨y, x, f⟩ : Σ u w : W, Q.Hom u w) ≠ a))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- 2-edge-connectivity of `x` and `y` in a quiver `Q` (accounting for parallel arrows). -/
def quiverTwoEdgeConn {W : Type*} (Q : Quiver W) (x y : W) : Prop :=
  (quiverUnderlyingGraph Q).Reachable x y ∧
    ∀ a : Σ u w : W, Q.Hom u w, (quiverDeleteArrowGraph Q a).Reachable x y
/-- Multigraph reticulation predicate on a finite quiver `Q`. -/
def IsQuiverReticulation {W : Type*} [Fintype W] (Q : Quiver W)
    [∀ u w : W, Fintype (Q.Hom u w)] (v : W) : Prop :=
  quiverInDegree Q v = 2 ∧ quiverOutDegree Q v = 1
/-- Number of multigraph reticulations in the `quiverTwoEdgeConn Q`-class of `x`. -/
noncomputable def quiverBlockReticulationCount {W : Type*} [Fintype W] (Q : Quiver W)
    [∀ u w : W, Fintype (Q.Hom u w)] (x : W) : ℕ :=
  (@Finset.filter W (fun v ↦ quiverTwoEdgeConn Q x v ∧ IsQuiverReticulation Q v)
    (Classical.decPred _) Finset.univ).card
/-- The level of a finite multigraph quiver `Q`. -/
noncomputable def quiverLevel {W : Type*} [Fintype W] (Q : Quiver W)
    [∀ u w : W, Fintype (Q.Hom u w)] : ℕ := Finset.univ.sup (quiverBlockReticulationCount Q)
lemma quiverLevel_def {W : Type*} [Fintype W] (Q : Quiver W) [∀ u w : W, Fintype (Q.Hom u w)] :
    quiverLevel Q = Finset.univ.sup (quiverBlockReticulationCount Q) := by rfl
variable {V : Type*} [Fintype V] {N G : Digraph V}
private noncomputable def smoothAnchor (hG : G.IsAcyclic) (z : V) : smoothedSet G :=
  (existsUnique_prefix_walk hG z).choose.1
private noncomputable def smoothAnchorWalk (hG : G.IsAcyclic) (z : V) :
    TauCeti.ArrowWalk G.AdjHom (smoothAnchor hG z).1 z := (existsUnique_prefix_walk hG z).choose.2
private lemma smoothAnchor_coe (hG : G.IsAcyclic) (u : smoothedSet G) : smoothAnchor hG u.1 = u :=
  congrArg Sigma.fst ((existsUnique_prefix_walk hG u.1).choose_spec.2 ⟨u, .nil _⟩ (by simp)).symm
private lemma smoothAnchor_eq_of_subdivision (hG : G.IsAcyclic) {a b : V} (hab : G.Adj a b)
    (hb : b ∈ subdivisionSet G) : smoothAnchor hG a = smoothAnchor hG b := by
  refine congrArg Sigma.fst ((existsUnique_prefix_walk hG b).choose_spec.2
    ⟨smoothAnchor hG a, (smoothAnchorWalk hG a).cons ⟨hab⟩⟩ fun v hv ↦ ?_)
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil
    (@Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ _ _ _), List.mem_append, List.mem_singleton] at hv
  exact hv.elim ((existsUnique_prefix_walk hG a).choose_spec.1 v) fun h ↦ h ▸ hb
private noncomputable def smoothedPathOfLastArc (hG : G.IsAcyclic) {a : V} {w : smoothedSet G}
    (haw : G.Adj a w.1) : SmoothedPath G (smoothAnchor hG a) w :=
  ⟨(smoothAnchorWalk hG a).cons ⟨haw⟩, Nat.succ_pos _, by
    rw [vertices_tail_dropLast_cons]; exact (existsUnique_prefix_walk hG a).choose_spec.1⟩
private lemma anchor_reachable_of_walk (hG : G.IsAcyclic) {e₀ : Sym2 V}
    (H : SimpleGraph (smoothedSet G)) (hH : ∀ (a : V) (w : smoothedSet G), G.Adj a w.1 →
      s(a, w.1) ≠ e₀ → H.Adj (smoothAnchor hG a) w) {s t : V}
    (W : (G.toSimpleGraphInclusive.deleteEdges {e₀}).Walk s t) :
    H.Reachable (smoothAnchor hG s) (smoothAnchor hG t) := by
  classical
  induction W with
  | nil => exact .rfl
  | @cons a b _ hadj _ ih =>
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj; refine Reachable.trans ?_ ih
    rcases hadj.1.2 with hfwd | hbwd
    · exact if hb : b ∈ subdivisionSet G then smoothAnchor_eq_of_subdivision hG hfwd hb ▸ .rfl
      else (smoothAnchor_coe hG ⟨b, mem_smoothedSet_iff.mpr hb⟩).symm ▸
        (hH a ⟨b, mem_smoothedSet_iff.mpr hb⟩ hfwd hadj.2).reachable
    · exact if ha : a ∈ subdivisionSet G then smoothAnchor_eq_of_subdivision hG hbwd ha ▸ .rfl
      else (smoothAnchor_coe hG ⟨a, mem_smoothedSet_iff.mpr ha⟩).symm ▸
        (hH b ⟨a, mem_smoothedSet_iff.mpr ha⟩ hbwd (Sym2.eq_swap ▸ hadj.2)).symm.reachable
private noncomputable def outSubdivStep {d : V} (hd : d ∈ subdivisionSet G) :
    {z : V // G.Adj d z} :=
  have hpos : 0 < G.outDegree d := by have := (mem_subdivisionSet_iff.mp hd).2; omega
  ⟨(outDegree_pos_iff.mp hpos).choose, (outDegree_pos_iff.mp hpos).choose_spec⟩
private noncomputable def terminalArc (hG : G.IsAcyclic) :
    {p : V × V // G.Adj p.1 p.2} → (w : smoothedSet G) × {z : V // G.Adj z w.1} :=
  WellFounded.fix (InvImage.wf (r := TransGen G.reverse.Adj) (fun e ↦ e.1.2)
    (by have : IsTrans V (TransGen G.reverse.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
        have : Std.Irrefl (TransGen G.reverse.Adj) := ⟨isAcyclic_reverse_iff.mpr hG⟩
        exact Finite.wellFounded_of_trans_of_irrefl (TransGen G.reverse.Adj)))
    fun ⟨(c, d), hcd⟩ rec ↦ by
      classical
      exact if hd : d ∈ subdivisionSet G then
        rec ⟨(d, (outSubdivStep hd).1), (outSubdivStep hd).2⟩ (.single (outSubdivStep hd).2)
      else ⟨⟨d, mem_smoothedSet_iff.mpr hd⟩, ⟨c, hcd⟩⟩
private lemma terminalArc_of_subdivision (hG : G.IsAcyclic) {c d d' : V} (hcd : G.Adj c d)
    (hd : d ∈ subdivisionSet G) (hdd' : G.Adj d d') :
    terminalArc hG ⟨(c, d), hcd⟩ = terminalArc hG ⟨(d, d'), hdd'⟩ := by
  rw [terminalArc, WellFounded.fix_eq]; simp only [hd, ↓reduceDIte]
  have heq := outNeighbor_eq_of_outDegree_one (mem_subdivisionSet_iff.mp hd).2
    (outSubdivStep hd).2 hdd'
  rw [show (⟨(d, (outSubdivStep hd).1), (outSubdivStep hd).2⟩ : {p : V × V // G.Adj p.1 p.2}) =
    ⟨(d, d'), hdd'⟩ from Subtype.ext (Prod.ext rfl heq)]
private lemma reachable_deleteEdges_of_terminalArc_ne (hG : G.IsAcyclic) {c d u y nxt : V}
    (hcd : G.Adj c d) (r : TauCeti.ArrowWalk G.AdjHom u y)
    (hsub : ∀ v ∈ r.vertices.tail, v ∈ subdivisionSet G) (hynxt : G.Adj y nxt)
    (hne : terminalArc hG ⟨(y, nxt), hynxt⟩ ≠ terminalArc hG ⟨(c, d), hcd⟩) :
    (G.toSimpleGraphInclusive.deleteEdges {s(c, d)}).Reachable u nxt := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  have hadj_step : ∀ {a' b' : V} (hab : G.Adj a' b'),
      terminalArc hG ⟨(a', b'), hab⟩ ≠ terminalArc hG ⟨(c, d), hcd⟩ →
      (G.toSimpleGraphInclusive.deleteEdges {s(c, d)}).Adj a' b' := fun {a' b'} hab hne' ↦
    deleteEdges_adj.mpr ⟨⟨by rintro rfl; exact hG _ (.single hab), .inl hab⟩, fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> subst h₁ h₂
      exacts [hne' rfl, hG _ (.tail (.single hab) hcd)]⟩
  induction r generalizing nxt with
  | nil => exact (hadj_step hynxt hne).reachable
  | @cons x z r' f ih =>
    have htail : (TauCeti.ArrowWalk.vertices (r'.cons f)).tail =
        (TauCeti.ArrowWalk.vertices r').tail ++ [z] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil (@Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ _ _ r')]
    exact (ih (fun v hv ↦ hsub v (htail ▸ List.mem_append_left _ hv)) f.down
      ((terminalArc_of_subdivision hG f.down (hsub z (by rw [htail]; simp)) hynxt).symm ▸
        hne)).trans (hadj_step hynxt hne).reachable
private lemma sigma3_eq {a b u w : smoothedSet G} {f : SmoothedPath G a b}
    {p : SmoothedPath G u w}
    (h : (⟨a, b, f⟩ : Σ u w : smoothedSet G, SmoothedPath G u w) = ⟨u, w, p⟩) :
    a = u ∧ b = w ∧ HEq f p := by cases h; exact ⟨rfl, rfl, .rfl⟩
theorem quiverTwoEdgeConn_smoothQuiver_iff (hG : G.IsAcyclic) (x y : smoothedSet G) :
    quiverTwoEdgeConn (smoothQuiver G) x y ↔ TwoEdgeConn G x.1 y.1 := by
  let _ : Quiver V := ⟨G.AdjHom⟩; constructor
  · rintro ⟨hunder, hdel⟩ e
    by_cases hall : ∀ (u w : smoothedSet G), SmoothedPath G u w →
        (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable u.1 w.1
    · obtain ⟨W⟩ := hunder; clear hdel; induction W with
      | nil => exact .rfl
      | @cons q₁ q₂ _ hadj _ ih =>
        exact (hadj.2.elim (fun ⟨p⟩ ↦ hall q₁ q₂ p) (fun ⟨p⟩ ↦ (hall q₂ q₁ p).symm)).trans ih
    · simp only [not_forall] at hall; obtain ⟨u₁, w₁, p₁, hnr⟩ := hall
      rcases reflTransGen_deleteEdges_or_mem hG
        (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁.walk⟩) e with hr | ⟨c, d, rfl, hcd, _, _⟩
      · exact (hnr hr).elim
      · rcases hta : terminalArc hG ⟨(c, d), hcd⟩ with ⟨w₀, ⟨z₀, hz₀⟩⟩
        let u₀ := smoothAnchor hG z₀; let p₀ := smoothedPathOfLastArc hG hz₀
        obtain ⟨W⟩ := hdel ⟨u₀, w₀, p₀⟩
        have hstep : ∀ {u w : smoothedSet G} (p : SmoothedPath G u w),
            (⟨u, w, p⟩ : Σ u w : smoothedSet G, SmoothedPath G u w) ≠ ⟨u₀, w₀, p₀⟩ →
            (G.toSimpleGraphInclusive.deleteEdges {s(c, d)}).Reachable u.1 w.1 :=
          fun {u w} p hne ↦ by
            obtain ⟨z, r, el, hp_eq⟩ := arrowWalk_eq_cons_of_length_pos p.walk p.one_le_length
            have hr_sub : ∀ v ∈ r.vertices.tail, v ∈ subdivisionSet G := by
              have h := p.mem_subdivisionSet; rwa [hp_eq, vertices_tail_dropLast_cons] at h
            refine reachable_deleteEdges_of_terminalArc_ne hG hcd r hr_sub el.down
              fun heq ↦ hne ?_
            rw [hta, terminalArc, WellFounded.fix_eq] at heq
            simp only [mem_smoothedSet_iff.mp w.2, ↓reduceDIte] at heq
            obtain ⟨rfl, hz_heq⟩ := Sigma.mk.inj_iff.mp heq
            obtain rfl : z = z₀ := congrArg Subtype.val (eq_of_heq hz_heq)
            obtain ⟨rfl, hr_heq⟩ := Sigma.mk.inj_iff.mp
              ((existsUnique_prefix_walk hG z).choose_spec.2 ⟨u, r⟩ hr_sub)
            obtain rfl : r = smoothAnchorWalk hG z := eq_of_heq hr_heq
            rw [show p = p₀ from SmoothedPath.ext (by cases el; exact hp_eq)]; rfl
        clear hunder hdel hnr; induction W with
        | nil => exact .rfl
        | @cons q₁ q₂ _ hadj _ ih =>
          rcases hadj.2 with ⟨p, hp⟩ | ⟨p, hp⟩
          exacts [(hstep p hp).trans ih, (hstep p hp).symm.trans ih]
  · intro hxy; rw [← smoothAnchor_coe hG x, ← smoothAnchor_coe hG y]
    have hloop : ∀ {a : V} {w : smoothedSet G} (haw : G.Adj a w.1), smoothAnchor hG a ≠ w := by
      intro a w haw h; have p := smoothedPathOfLastArc hG haw
      cases h; exact (isEmpty_smoothedPath_self hG _).false p
    refine ⟨let ⟨W⟩ := hxy s(x.1, x.1); anchor_reachable_of_walk hG
      (quiverUnderlyingGraph (smoothQuiver G))
      (fun a w haw _ ↦ ⟨hloop haw, .inl ⟨smoothedPathOfLastArc hG haw⟩⟩) W,
      fun ⟨u₀, w₀, p₀⟩ ↦ ?_⟩
    obtain ⟨z₀, r₀, e₀, hp₀_eq⟩ := arrowWalk_eq_cons_of_length_pos p₀.walk p₀.one_le_length
    obtain ⟨W⟩ := hxy s(z₀, w₀.1)
    refine anchor_reachable_of_walk hG (quiverDeleteArrowGraph (smoothQuiver G) ⟨u₀, w₀, p₀⟩)
      (fun a w haw hne_e ↦ ⟨hloop haw,
        .inl ⟨smoothedPathOfLastArc hG haw, fun heq ↦ hne_e ?_⟩⟩) W
    obtain ⟨rfl, rfl, heq₃⟩ := sigma3_eq heq
    exact Quiver.Path.obj_eq_of_cons_eq_cons
      ((congrArg SmoothedPath.walk (eq_of_heq heq₃)).trans hp₀_eq) ▸ rfl
theorem quiverLevel_smoothQuiver_eq_level (hG : G.IsAcyclic) :
    quiverLevel (smoothQuiver G) = level G := by
  have hsm : ∀ {v : V}, IsReticulation G v → v ∈ smoothedSet G := fun h ↦ by
    obtain ⟨hin, hout⟩ := isReticulation_iff.mp h
    rw [mem_smoothedSet_iff, mem_subdivisionSet_iff]; omega
  have hcnt : ∀ x : smoothedSet G, quiverBlockReticulationCount (smoothQuiver G) x =
      blockReticulationCount G (blockOf G x.1) := fun x ↦ by
    classical
    rw [quiverBlockReticulationCount, ← Set.ncard_coe_finset, blockReticulationCount_eq_ncard,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1; ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, quiverTwoEdgeConn_smoothQuiver_iff hG, IsQuiverReticulation,
      quiverInDegree_smoothQuiver hG, quiverOutDegree_smoothQuiver hG, Set.mem_ofPred_eq,
      mem_verts_blockOf_iff, ← isReticulation_iff]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨⟨v, hsm h.2⟩, h, rfl⟩⟩
  rw [quiverLevel_def, level_eq_sup_univ_blockOf]
  refine le_antisymm (Finset.sup_le fun x _ ↦ hcnt x ▸
    Finset.le_sup (f := fun z : V ↦ blockReticulationCount G (blockOf G z)) (Finset.mem_univ x.1))
    (Finset.sup_le fun x _ ↦ ?_)
  by_cases h0 : blockReticulationCount G (blockOf G x) = 0
  · omega
  · obtain ⟨v, hxv, hret⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (blockReticulationCount_eq_ncard G (blockOf G x) ▸ Nat.pos_of_ne_zero h0)
    rw [blockOf_eq_iff.mpr (mem_verts_blockOf_iff.mp hxv), ← hcnt ⟨v, hsm hret⟩]
    exact Finset.le_sup (Finset.mem_univ (⟨v, hsm hret⟩ : smoothedSet G))
theorem IsSupportNetwork.quiverLevel_smoothQuiver_eq_level (hG : IsSupportNetwork N G) :
    quiverLevel (smoothQuiver G) = level G :=
  Papers.arxiv_2505_11947.quiverLevel_smoothQuiver_eq_level hG.isAcyclic
theorem level_smoothSimple_eq_level_of_subsingleton (hG : G.IsAcyclic)
    (hsub : ∀ u w : smoothedSet G, Subsingleton (SmoothedPath G u w)) :
    level (smoothSimple G) = level G := by
  let Γ := (smoothSimple G).toSimpleGraphInclusive; let Q := smoothQuiver G
  have mkA {c d} (f : SmoothedPath G c d) := (smoothSimple_adj G c d).mpr ⟨f⟩
  have hno2 {c d} (f₁ : SmoothedPath G c d) (f₂ : SmoothedPath G d c) : False :=
    (isAcyclic_smoothSimple hG) c (.tail (.single (mkA f₁)) (mkA f₂))
  have hle_u : Γ ≤ quiverUnderlyingGraph Q := fun a b h ↦
    ⟨h.1, h.2.imp (smoothSimple_adj G a b).mp (smoothSimple_adj G b a).mp⟩
  have hconn_iff : ∀ x y : smoothedSet G,
      TwoEdgeConn (smoothSimple G) x y ↔ quiverTwoEdgeConn Q x y := fun x y ↦ by
    refine ⟨fun hxy ↦ ⟨hxy.reachable.mono hle_u, fun ⟨u, w, p⟩ ↦ ?_⟩, fun ⟨hreach, hdel⟩ e ↦ ?_⟩
    · refine (hxy s(u, w)).mono (show Γ.deleteEdges {s(u, w)} ≤
        quiverDeleteArrowGraph Q ⟨u, w, p⟩ from fun a b h ↦ ?_)
      rw [deleteEdges_adj, Set.mem_singleton_iff] at h
      refine ⟨h.1.1, h.1.2.elim (fun hab ↦ ?_) fun hba ↦ ?_⟩
      · obtain ⟨f⟩ := (smoothSimple_adj G a b).mp hab
        exact .inl ⟨f, fun heq ↦ h.2 (by obtain ⟨rfl, rfl, -⟩ := sigma3_eq heq; rfl)⟩
      · obtain ⟨f⟩ := (smoothSimple_adj G b a).mp hba; refine .inr ⟨f, fun heq ↦ h.2 ?_⟩
        obtain ⟨rfl, rfl, -⟩ := sigma3_eq heq; exact Sym2.eq_swap
    · by_cases hex : ∃ u w : smoothedSet G, e = s(u, w) ∧ Nonempty (SmoothedPath G u w)
      · obtain ⟨u, w, rfl, ⟨p⟩⟩ := hex
        refine (hdel ⟨u, w, p⟩).mono (show quiverDeleteArrowGraph Q ⟨u, w, p⟩ ≤
          Γ.deleteEdges {s(u, w)} from fun a b ⟨hab, h⟩ ↦ deleteEdges_adj.mpr ?_)
        rcases h with ⟨f, hf⟩ | ⟨f, hf⟩
        · refine ⟨⟨hab, .inl (mkA f)⟩, fun hs ↦ ?_⟩
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hf (by rw [(hsub a b).elim f p]), hno2 f p]
        · refine ⟨⟨hab, .inr (mkA f)⟩, fun hs ↦ ?_⟩
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hno2 f p, hf (by rw [(hsub b a).elim f p])]
      · refine hreach.mono (show quiverUnderlyingGraph Q ≤ Γ.deleteEdges {e} from
          fun a b hab ↦ deleteEdges_adj.mpr ?_)
        rcases hab.2 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        exacts [⟨⟨hab.1, .inl (mkA f)⟩, fun hs ↦ hex ⟨a, b, hs.symm, ⟨f⟩⟩⟩,
          ⟨⟨hab.1, .inr (mkA f)⟩, fun hs ↦ hex ⟨b, a, hs.symm.trans Sym2.eq_swap, ⟨f⟩⟩⟩]
  rw [← quiverLevel_smoothQuiver_eq_level hG, level_eq_sup_univ_blockOf, quiverLevel_def]
  refine Finset.sup_congr rfl fun x _ ↦ ?_; classical
  rw [blockReticulationCount_eq_ncard, quiverBlockReticulationCount, ← Set.ncard_coe_finset]
  congr 1; ext v
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    mem_verts_blockOf_iff, hconn_iff, isReticulation_iff, IsQuiverReticulation,
    inDegree_smoothSimple_of_subsingleton hG hsub, outDegree_smoothSimple_of_subsingleton hG hsub,
    quiverInDegree_smoothQuiver hG, quiverOutDegree_smoothQuiver hG]; rfl
theorem IsSimpleSupportNetwork.level_smoothSimple_eq_level (hG : IsSimpleSupportNetwork N G) :
    level (smoothSimple G) = level G :=
  let ⟨hGs, hsub⟩ := isSimpleSupportNetwork_iff_isSupportNetwork_and_subsingleton.mp hG
  level_smoothSimple_eq_level_of_subsingleton hGs.isAcyclic hsub
end SmoothingInvariance

/-! ### 4. Block Monotonicity and Minimal-Support-Network Search-Space Reduction -/
section BlockMonotonicity
variable {V : Type*} [Fintype V] {N G G' : Digraph V}
theorem IsSupportNetwork.isReticulation_mono (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) (hG' : IsSupportNetwork N G') (hle : G ≤ G') {v : V}
    (hv : IsReticulation G v) : IsReticulation G' v := by
  have h2 := (hG.isReticulation_iff_inDegree_eq_two hN).mp hv
  have := inDegree_mono hle v; have := (inDegree_mono hG'.le v).trans (hN.inDegree_le_two v)
  exact (hG'.isReticulation_iff_inDegree_eq_two hN).mpr (by omega)
theorem level_mono_of_isSupportNetwork (hN : IsRootedBinaryPhylogeneticNetwork N)
    (hG : IsSupportNetwork N G) (hG' : IsSupportNetwork N G') (hle : G ≤ G') :
    level G ≤ level G' := by
  rw [level_def]; refine Finset.sup_le fun B hB ↦ ?_
  obtain ⟨B', hB', hverts, -⟩ := (mem_blocksFinset_iff.mp hB).exists_isBlock_of_le hle
  refine le_trans ?_ hB'.blockReticulationCount_le_level
  rw [blockReticulationCount_eq_ncard, blockReticulationCount_eq_ncard]
  exact Set.ncard_le_ncard (fun _ hv ↦ ⟨hverts hv.1, hG.isReticulation_mono hN hG' hle hv.2⟩)
    (Set.toFinite _)
theorem exists_mem_minimalSupportNetworks_le (hG' : G' ∈ supportNetworks N) :
    ∃ G ∈ minimalSupportNetworks N, G ≤ G' := by
  classical
  let S : Finset (Digraph V) := (supportNetworks N).filter (· ≤ G')
  obtain ⟨G, hGS, hmin⟩ :=
    Finset.exists_min_image S arcCount ⟨G', Finset.mem_filter.mpr ⟨hG', le_rfl⟩⟩
  obtain ⟨hG_sup, hGle⟩ := Finset.mem_filter.mp hGS
  refine ⟨G, mem_minimalSupportNetworks_iff.mpr ⟨mem_supportNetworks_iff.mp hG_sup, ?_⟩, hGle⟩
  intro H hHs hHG
  have hcard : G.arcCount ≤ H.arcCount :=
    hmin H (Finset.mem_filter.mpr ⟨mem_supportNetworks_iff.mpr hHs, hHG.trans hGle⟩)
  rw [arcCount_def, arcCount_def] at hcard
  have heq := Set.eq_of_subset_of_ncard_le (fun _ he ↦ hHG he) hcard (Set.toFinite _)
  exact fun u v huv ↦ (heq ▸ huv : (u, v) ∈ H.arcSet)
theorem exists_mem_minimalSupportNetworks_level_eq_baseLevel
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    ∃ G ∈ minimalSupportNetworks N, level G = baseLevel N := by
  obtain ⟨G', hG'_mem, hG'_lev⟩ := exists_mem_supportNetworks_level_eq_baseLevel hN
  obtain ⟨G, hG_min, hle⟩ := exists_mem_minimalSupportNetworks_le hG'_mem
  have hG_sup := mem_supportNetworks_iff.mp
    (minimalSupportNetworks_subset_supportNetworks N hG_min)
  exact ⟨G, hG_min, le_antisymm
    ((level_mono_of_isSupportNetwork hN hG_sup (mem_supportNetworks_iff.mp hG'_mem) hle).trans_eq
      hG'_lev) (baseLevel_le_level_of_isSupportNetwork hG_sup)⟩
theorem baseLevel_eq_sInf_minimalSupportNetworks (hN : IsRootedBinaryPhylogeneticNetwork N) :
    baseLevel N = sInf (level '' (minimalSupportNetworks N : Set (Digraph V))) := by
  obtain ⟨G₀, hG₀, hlev₀⟩ := exists_mem_minimalSupportNetworks_level_eq_baseLevel hN
  have hmem₀ : level G₀ ∈ level '' (minimalSupportNetworks N : Set (Digraph V)) := ⟨G₀, hG₀, rfl⟩
  refine le_antisymm (le_csInf ⟨_, hmem₀⟩ ?_) ((Nat.sInf_le hmem₀).trans_eq hlev₀)
  rintro _ ⟨G, hG, rfl⟩; exact baseLevel_le_level_of_isSupportNetwork
    (mem_supportNetworks_iff.mp (minimalSupportNetworks_subset_supportNetworks N hG))
end BlockMonotonicity
end Papers.arxiv_2505_11947
