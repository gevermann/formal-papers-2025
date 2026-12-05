module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# DAGs, Out-Trees, Phylogenetic Networks, Paths, and Downward-Closed Subforests

Foundational structural lemmas on finite DAGs, out-trees, phylogenetic networks and trees,
`addRoot`, directed paths (`DirPath`), and downward-closed subforests / top-arc sets for
*Exploiting Low Scanwidth to Resolve Soft Polytomies* (`arXiv:2511.20771`).
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

namespace FinDigraph

/-! ### DAG and Reachability Lemmas -/

section DAGLemmas

variable {V : Type*}

/-- In a DAG, strict reachability coincides with `TransGen` on `D.verts`. -/
theorem IsDAG.strictReaches_iff_transGen {D : FinDigraph V} (hD : D.IsDAG) {u v : V} :
    D.StrictReaches u v ↔ Relation.TransGen D.toDigraph.Adj u v := by
  constructor
  · rintro ⟨⟨_, _, hrt⟩, hne⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left (Ne.symm hne)
  · intro ht
    have hu : u ∈ D.verts := by
      induction ht with
      | single h => exact D.fst_mem_verts h
      | tail _ _ ih => exact ih
    have hv : v ∈ D.verts := by
      cases ht with
      | single h => exact D.snd_mem_verts h
      | tail _ h => exact D.snd_mem_verts h
    exact ⟨⟨hu, hv, ht.to_reflTransGen⟩, fun heq => hD.acyclic u (heq ▸ ht)⟩

/-- Strict reachability in a DAG is irreflexive. -/
theorem IsDAG.not_strictReaches_self {D : FinDigraph V} {u : V} : ¬ D.StrictReaches u u :=
  fun h => h.ne rfl

/-- Reachability in a DAG is antisymmetric. -/
theorem IsDAG.antisymm_reaches {D : FinDigraph V} (hD : D.IsDAG) {u v : V}
    (h1 : D.Reaches u v) (h2 : D.Reaches v u) : u = v := by
  by_contra hne
  have ht1 := hD.strictReaches_iff_transGen.mp ⟨h1, hne⟩
  have ht2 := hD.strictReaches_iff_transGen.mp ⟨h2, Ne.symm hne⟩
  exact hD.acyclic u (ht1.trans ht2)

/-- Transitivity: `u >_D v ≥_D w → u >_D w` in a DAG. -/
theorem IsDAG.strictReaches_of_strict_reaches {D : FinDigraph V} (hD : D.IsDAG) {u v w : V}
    (h1 : D.StrictReaches u v) (h2 : D.Reaches v w) : D.StrictReaches u w :=
  ⟨reaches_trans h1.reaches h2, fun heq => h1.ne (hD.antisymm_reaches h1.reaches (heq ▸ h2))⟩

/-- Transitivity: `u ≥_D v >_D w → u >_D w` in a DAG. -/
theorem IsDAG.strictReaches_of_reaches_strict {D : FinDigraph V} (hD : D.IsDAG) {u v w : V}
    (h1 : D.Reaches u v) (h2 : D.StrictReaches v w) : D.StrictReaches u w :=
  ⟨reaches_trans h1 h2.reaches, fun heq => h2.ne (hD.antisymm_reaches h2.reaches (heq ▸ h1))⟩

/-- Transitivity of strict reachability in a DAG. -/
theorem IsDAG.strictReaches_trans {D : FinDigraph V} (hD : D.IsDAG) {u v w : V}
    (h1 : D.StrictReaches u v) (h2 : D.StrictReaches v w) : D.StrictReaches u w :=
  hD.strictReaches_of_strict_reaches h1 h2.reaches

/-- Strict reachability is asymmetric in a DAG. -/
theorem IsDAG.not_reaches_of_strictReaches {D : FinDigraph V} (hD : D.IsDAG) {u v : V}
    (h : D.StrictReaches u v) : ¬ D.Reaches v u :=
  fun hvu => h.ne (hD.antisymm_reaches h.reaches hvu)

/-- Reachability along a subdigraph lifts to the superdigraph. -/
theorem IsSubdigraph.reaches {D' D : FinDigraph V} (hsub : D'.IsSubdigraph D) {u v : V}
    (h : D'.Reaches u v) : D.Reaches u v :=
  ⟨hsub.verts_subset h.src_mem, hsub.verts_subset h.tgt_mem,
    Relation.ReflTransGen.mono (fun _ _ hab => hsub.arcs_subset hab) _ _ h.path⟩

/-- Strict reachability along a subdigraph lifts to the superdigraph. -/
theorem IsSubdigraph.strictReaches {D' D : FinDigraph V} (hsub : D'.IsSubdigraph D) {u v : V}
    (h : D'.StrictReaches u v) : D.StrictReaches u v :=
  ⟨hsub.reaches h.reaches, h.ne⟩

/-- In a finite DAG, the strict-ancestor finset grows strictly along every strict reachability. -/
theorem IsDAG.card_ancestors_lt {D : FinDigraph V} (hD : D.IsDAG) {u v : V}
    (huv : D.StrictReaches u v) :
    (@Finset.filter _ (fun w => D.StrictReaches w u) (Classical.decPred _) D.verts).card <
    (@Finset.filter _ (fun w => D.StrictReaches w v) (Classical.decPred _) D.verts).card := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hD.strictReaches_trans hw.2 huv⟩
  · intro heq
    have hu : u ∈ D.verts.filter fun w => D.StrictReaches w v :=
      Finset.mem_filter.mpr ⟨huv.reaches.src_mem, huv⟩
    rw [← heq, Finset.mem_filter] at hu
    exact hu.2.ne rfl

/-- In a finite DAG, the descendant finset shrinks strictly along every strict reachability. -/
theorem IsDAG.card_descendants_lt {D : FinDigraph V} (hD : D.IsDAG) {u v : V}
    (huv : D.StrictReaches u v) :
    (@Finset.filter _ (fun w => D.StrictReaches v w) (Classical.decPred _) D.verts).card <
    (@Finset.filter _ (fun w => D.StrictReaches u w) (Classical.decPred _) D.verts).card := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hD.strictReaches_trans huv hw.2⟩
  · intro heq
    have hv : v ∈ D.verts.filter fun w => D.StrictReaches u w :=
      Finset.mem_filter.mpr ⟨huv.reaches.tgt_mem, huv⟩
    rw [← heq, Finset.mem_filter] at hv
    exact hv.2.ne rfl

/-- Well-foundedness of `fun a b => D.StrictReaches a b` (top-down) in a finite DAG. -/
theorem IsDAG.wf_strictReaches {D : FinDigraph V} (hD : D.IsDAG) :
    WellFounded fun a b => D.StrictReaches a b := by
  classical
  exact Subrelation.wf (fun hab => hD.card_ancestors_lt hab)
    (InvImage.wf (fun v => (D.verts.filter fun w => D.StrictReaches w v).card)
      Nat.lt_wfRel.wf)

/-- Well-foundedness of `fun a b => D.StrictReaches b a` (bottom-up) in a finite DAG. -/
theorem IsDAG.wf_strictReaches_rev {D : FinDigraph V} (hD : D.IsDAG) :
    WellFounded fun a b => D.StrictReaches b a := by
  classical
  exact Subrelation.wf (fun hab => hD.card_descendants_lt hab)
    (InvImage.wf (fun v => (D.verts.filter fun w => D.StrictReaches v w).card)
      Nat.lt_wfRel.wf)

/-- Every vertex in a finite DAG is reachable from some root. -/
theorem IsDAG.exists_root_reaches [DecidableEq V] {D : FinDigraph V} (hD : D.IsDAG)
    {v : V} (hv : v ∈ D.verts) : ∃ r, D.IsRoot r ∧ D.Reaches r v := by
  induction v using hD.wf_strictReaches.induction with
  | h v ih =>
    by_cases h0 : D.inDeg v = 0
    · exact ⟨v, ⟨hv, h0⟩, reaches_refl hv⟩
    · have hne : (D.inNeighbors v).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨u, hu⟩ := hne
      have huv : (u, v) ∈ D.arcs := mem_inNeighbors.mp hu
      obtain ⟨r, hr, hru⟩ := ih u (strictReaches_of_arc huv) (D.fst_mem_verts huv)
      exact ⟨r, hr, reaches_trans hru (reaches_of_arc huv)⟩

/-- Every vertex in a finite DAG reaches some leaf. -/
theorem IsDAG.exists_leaf_reaches [DecidableEq V] {D : FinDigraph V} (hD : D.IsDAG)
    {v : V} (hv : v ∈ D.verts) : ∃ ℓ ∈ D.leaves, D.Reaches v ℓ := by
  induction v using hD.wf_strictReaches_rev.induction with
  | h v ih =>
    by_cases h0 : D.outDeg v = 0
    · exact ⟨v, mem_leaves.mpr ⟨hv, h0⟩, reaches_refl hv⟩
    · have hne : (D.outNeighbors v).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨w, hw⟩ := hne
      have hvw : (v, w) ∈ D.arcs := mem_outNeighbors.mp hw
      obtain ⟨ℓ, hℓ, hwℓ⟩ := ih w (strictReaches_of_arc hvw) (D.snd_mem_verts hvw)
      exact ⟨ℓ, hℓ, reaches_trans (reaches_of_arc hvw) hwℓ⟩

/-- In a rooted DAG, the unique root reaches every vertex. -/
theorem IsDAG.root_reaches [DecidableEq V] {D : FinDigraph V} (hD : D.IsDAG) (hR : D.IsRooted)
    {v : V} (hv : v ∈ D.verts) : D.Reaches (D.root hR) v := by
  obtain ⟨r, hr, hrv⟩ := hD.exists_root_reaches hv
  rwa [D.eq_root_of_isRoot hR hr] at hrv

/-- Every rooted DAG is weakly connected. -/
theorem IsDAG.isWeaklyConnected_of_isRooted [DecidableEq V] {D : FinDigraph V} (hD : D.IsDAG)
    (hR : D.IsRooted) : D.IsWeaklyConnected := by
  refine ⟨hD.verts_nonempty, fun u hu v hv => ?_⟩
  have hru := (hD.root_reaches hR hu).path
  have hrv := (hD.root_reaches hR hv).path
  have h1 : Relation.ReflTransGen (fun x y => (x, y) ∈ D.arcs ∨ (y, x) ∈ D.arcs) u (D.root hR) := by
    clear hu
    induction hru with
    | refl => exact .refl
    | tail _ hab ih => exact Relation.ReflTransGen.head (Or.inr hab) ih
  have h2 : Relation.ReflTransGen (fun x y => (x, y) ∈ D.arcs ∨ (y, x) ∈ D.arcs) (D.root hR) v :=
    Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hrv
  exact h1.trans h2

/-- A strict reachability step decomposes into a first arc followed by reachability. -/
theorem strictReaches_iff_exists_arc_reaches {D : FinDigraph V} (hD : D.IsDAG) {u v : V} :
    D.StrictReaches u v ↔ ∃ w, (u, w) ∈ D.arcs ∧ D.Reaches w v := by
  constructor
  · intro huv
    have ht := hD.strictReaches_iff_transGen.mp huv
    rcases Relation.TransGen.head'_iff.mp ht with ⟨w, huw, hrt⟩
    exact ⟨w, huw, D.snd_mem_verts huw, huv.reaches.tgt_mem, hrt⟩
  · rintro ⟨w, huw, hwv⟩
    exact hD.strictReaches_of_strict_reaches (strictReaches_of_arc huw) hwv

/-- A strict reachability step decomposes into reachability followed by a last arc. -/
theorem strictReaches_iff_exists_reaches_arc {D : FinDigraph V} (hD : D.IsDAG) {u v : V} :
    D.StrictReaches u v ↔ ∃ w, D.Reaches u w ∧ (w, v) ∈ D.arcs := by
  constructor
  · intro huv
    have ht := hD.strictReaches_iff_transGen.mp huv
    cases ht with
    | single h => exact ⟨u, reaches_refl (D.fst_mem_verts h), h⟩
    | tail h' h => exact ⟨_, ⟨huv.reaches.src_mem, D.fst_mem_verts h, h'.to_reflTransGen⟩, h⟩
  · rintro ⟨w, huw, hwv⟩
    exact hD.strictReaches_of_reaches_strict huw (strictReaches_of_arc hwv)

end DAGLemmas

/-! ### Out-Tree Lemmas -/

section OutTreeLemmas

variable {V : Type*} [DecidableEq V]

/-- Every non-root vertex in an out-tree has in-degree `1`. -/
theorem IsOutTree.inDeg_eq_one {T : FinDigraph V} (hT : T.IsOutTree) {v : V}
    (hv : v ∈ T.verts) (hne : v ≠ T.root hT.isRooted) : T.inDeg v = 1 := by
  have hle : T.inDeg v ≤ 1 := hT.inDeg_le_one v hv
  have hne0 : T.inDeg v ≠ 0 := fun h0 => hne (T.eq_root_of_isRoot hT.isRooted ⟨hv, h0⟩)
  omega

/-- Every non-root vertex in an out-tree has a unique parent. -/
theorem IsOutTree.existsUnique_parent {T : FinDigraph V} (hT : T.IsOutTree) {v : V}
    (hv : v ∈ T.verts) (hne : v ≠ T.root hT.isRooted) : ∃! p, (p, v) ∈ T.arcs := by
  have h1 : (T.inNeighbors v).card = 1 := hT.inDeg_eq_one hv hne
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  refine ⟨p, mem_inNeighbors.mp (hp ▸ Finset.mem_singleton_self p), fun q hq => ?_⟩
  have hqm : q ∈ T.inNeighbors v := mem_inNeighbors.mpr hq
  rw [hp, Finset.mem_singleton] at hqm
  exact hqm

/-- The unique parent of a non-root vertex in an out-tree. -/
noncomputable def IsOutTree.parent {T : FinDigraph V} (hT : T.IsOutTree) {v : V}
    (hv : v ∈ T.verts) (hne : v ≠ T.root hT.isRooted) : V :=
  (hT.existsUnique_parent hv hne).choose

/-- The arc `(parent v, v)` belongs to `T.arcs`. -/
theorem IsOutTree.parent_arc {T : FinDigraph V} (hT : T.IsOutTree) {v : V}
    (hv : v ∈ T.verts) (hne : v ≠ T.root hT.isRooted) : (hT.parent hv hne, v) ∈ T.arcs :=
  (hT.existsUnique_parent hv hne).choose_spec.1

/-- Any parent of `v` equals `hT.parent hv hne`. -/
theorem IsOutTree.eq_parent {T : FinDigraph V} (hT : T.IsOutTree) {v p : V}
    (hv : v ∈ T.verts) (hne : v ≠ T.root hT.isRooted) (hp : (p, v) ∈ T.arcs) :
    p = hT.parent hv hne :=
  (hT.existsUnique_parent hv hne).choose_spec.2 p hp

/-- In an out-tree, `u >_T v` iff `u ≥_T parent(v)` for non-root `v`. -/
theorem IsOutTree.strictReaches_iff_reaches_parent {T : FinDigraph V} (hT : T.IsOutTree)
    {u v : V} (hv : v ∈ T.verts) (hne : v ≠ T.root hT.isRooted) :
    T.StrictReaches u v ↔ T.Reaches u (hT.parent hv hne) := by
  rw [strictReaches_iff_exists_reaches_arc hT.isDAG]
  constructor
  · rintro ⟨w, huw, hwv⟩
    rwa [hT.eq_parent hv hne hwv] at huw
  · intro hup
    exact ⟨hT.parent hv hne, hup, hT.parent_arc hv hne⟩

/-- In an out-tree, the ancestors of any vertex are linearly ordered by `≥_T`. -/
theorem IsOutTree.ancestors_linear {T : FinDigraph V} (hT : T.IsOutTree) {u v w : V}
    (huw : T.Reaches u w) (hvw : T.Reaches v w) : T.Reaches u v ∨ T.Reaches v u := by
  induction w using hT.isDAG.wf_strictReaches.induction with
  | h w ih =>
    by_cases hu : u = w
    · subst hu; exact Or.inr hvw
    by_cases hv : v = w
    · subst hv; exact Or.inl huw
    have hw_ne_root : w ≠ T.root hT.isRooted := by
      intro hroot
      rw [hroot] at huw hu
      obtain ⟨p, _, hpw⟩ := (strictReaches_iff_exists_reaches_arc hT.isDAG).mp ⟨huw, hu⟩
      exact (inDeg_eq_zero_iff.mp (T.inDeg_root hT.isRooted)) p hpw
    have hup := (hT.strictReaches_iff_reaches_parent huw.tgt_mem hw_ne_root).mp ⟨huw, hu⟩
    have hvp := (hT.strictReaches_iff_reaches_parent hvw.tgt_mem hw_ne_root).mp ⟨hvw, hv⟩
    exact ih (hT.parent huw.tgt_mem hw_ne_root)
      (strictReaches_of_arc (hT.parent_arc huw.tgt_mem hw_ne_root)) hup hvp

/-- Distinct children of a vertex in an out-tree have disjoint descendant sets. -/
theorem IsOutTree.disjoint_reaches_of_ne_children {T : FinDigraph V} (hT : T.IsOutTree)
    {v q₁ q₂ w : V} (hq₁ : (v, q₁) ∈ T.arcs) (hq₂ : (v, q₂) ∈ T.arcs) (hne : q₁ ≠ q₂)
    (h1 : T.Reaches q₁ w) (h2 : T.Reaches q₂ w) : False := by
  rcases hT.ancestors_linear h1 h2 with h12 | h21
  · have hq2_ne : q₂ ≠ T.root hT.isRooted := fun hr =>
      (inDeg_eq_zero_iff.mp (T.inDeg_root hT.isRooted)) v (hr ▸ hq₂)
    have hq1_p := (hT.strictReaches_iff_reaches_parent (T.snd_mem_verts hq₂) hq2_ne).mp ⟨h12, hne⟩
    rw [← hT.eq_parent (T.snd_mem_verts hq₂) hq2_ne hq₂] at hq1_p
    exact hT.isDAG.not_reaches_of_strictReaches (strictReaches_of_arc hq₁) hq1_p
  · have hq1_ne : q₁ ≠ T.root hT.isRooted := fun hr =>
      (inDeg_eq_zero_iff.mp (T.inDeg_root hT.isRooted)) v (hr ▸ hq₁)
    have hq2_p := (hT.strictReaches_iff_reaches_parent (T.snd_mem_verts hq₁) hq1_ne).mp
      ⟨h21, Ne.symm hne⟩
    rw [← hT.eq_parent (T.snd_mem_verts hq₁) hq1_ne hq₁] at hq2_p
    exact hT.isDAG.not_reaches_of_strictReaches (strictReaches_of_arc hq₂) hq2_p

/-- Leaves of `D_u` are precisely the leaves of `D` reachable from `u`. -/
theorem mem_subtree_leaves {D : FinDigraph V} {u ℓ : V} :
    ℓ ∈ (D.subtree u).leaves ↔ ℓ ∈ D.leaves ∧ D.Reaches u ℓ := by
  rw [mem_leaves, mem_subtree_verts, mem_leaves]
  constructor
  · rintro ⟨huℓ, hout⟩
    refine ⟨⟨huℓ.tgt_mem, outDeg_eq_zero_iff.mpr fun w hℓw => ?_⟩, huℓ⟩
    have := (outDeg_eq_zero_iff.mp hout) w
    exact this (mem_subtree_arcs.mpr ⟨hℓw, huℓ, reaches_trans huℓ (reaches_of_arc hℓw)⟩)
  · rintro ⟨⟨_, hout⟩, huℓ⟩
    refine ⟨huℓ, outDeg_eq_zero_iff.mpr fun w hℓw => ?_⟩
    exact (outDeg_eq_zero_iff.mp hout) w (mem_subtree_arcs.mp hℓw).1

/-- Every vertex `u ∈ V(D)` of a DAG has at least one leaf in `D_u`. -/
theorem IsDAG.subtree_leaves_nonempty {D : FinDigraph V} (hD : D.IsDAG) {u : V} (hu : u ∈ D.verts) :
    (D.subtree u).leaves.Nonempty := by
  obtain ⟨ℓ, hℓ, huℓ⟩ := hD.exists_leaf_reaches hu
  exact ⟨ℓ, mem_subtree_leaves.mpr ⟨hℓ, huℓ⟩⟩

end OutTreeLemmas

/-! ### Phylogenetic Networks, Trees, and `addRoot` -/

section NetworkLemmas

variable {V : Type*} [DecidableEq V]

/-- Every leaf of a phylogenetic network has in-degree `1`. -/
theorem IsNetwork.inDeg_eq_one_of_mem_leaves {N : FinDigraph V} (hN : N.IsNetwork) {ℓ : V}
    (hℓ : ℓ ∈ N.leaves) : N.inDeg ℓ = 1 := by
  rw [mem_leaves] at hℓ
  have hne : ℓ ≠ N.root hN.isRooted := by
    intro hr
    have h2 := hN.root_outDeg
    rw [← hr, hℓ.2] at h2
    omega
  rcases hN.nonroot_deg ℓ hℓ.1 hne with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1
  · omega

/-- Every phylogenetic network has maximum out-degree at least `2`. -/
theorem IsNetwork.two_le_maxOutDeg {N : FinDigraph V} (hN : N.IsNetwork) : 2 ≤ N.maxOutDeg :=
  hN.root_outDeg.trans (outDeg_le_maxOutDeg (N.root_mem_verts hN.isRooted))

/-- Every non-leaf vertex of a phylogenetic tree has out-degree at least `2`. -/
theorem IsTree.two_le_outDeg_of_not_leaf {T : FinDigraph V} (hT : T.IsTree) {v : V}
    (hv : v ∈ T.verts) (hnl : v ∉ T.leaves) : 2 ≤ T.outDeg v := by
  have hne0 : T.outDeg v ≠ 0 := fun h0 => hnl (mem_leaves.mpr ⟨hv, h0⟩)
  by_cases hr : v = T.root hT.isNetwork.isRooted
  · rw [hr]; exact hT.isNetwork.root_outDeg
  · have hreq : T.root hT.isOutTree.isRooted = T.root hT.isNetwork.isRooted :=
      T.eq_root_of_isRoot hT.isNetwork.isRooted (T.root_isRoot hT.isOutTree.isRooted)
    have hin : T.inDeg v = 1 := hT.isOutTree.inDeg_eq_one hv (hreq.symm ▸ hr)
    rcases hT.isNetwork.nonroot_deg v hv hr with ⟨_, hne1⟩ | ⟨_, hne1⟩
    · omega
    · exact absurd hin hne1

/-- Every non-leaf vertex of a phylogenetic tree has at least `2` leaves in its subtree. -/
theorem IsTree.two_le_card_subtree_leaves {T : FinDigraph V} (hT : T.IsTree) {v : V}
    (hv : v ∈ T.verts) (hnl : v ∉ T.leaves) : 2 ≤ (T.subtree v).leaves.card := by
  have h2 : 2 ≤ (T.outNeighbors v).card := hT.two_le_outDeg_of_not_leaf hv hnl
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.outNeighbors v).card)
  have ha₁ : (v, q₁) ∈ T.arcs := mem_outNeighbors.mp hq₁
  have ha₂ : (v, q₂) ∈ T.arcs := mem_outNeighbors.mp hq₂
  obtain ⟨ℓ₁, hℓ₁, hq₁ℓ₁⟩ := hT.isNetwork.isDAG.exists_leaf_reaches (T.snd_mem_verts ha₁)
  obtain ⟨ℓ₂, hℓ₂, hq₂ℓ₂⟩ := hT.isNetwork.isDAG.exists_leaf_reaches (T.snd_mem_verts ha₂)
  have hℓne : ℓ₁ ≠ ℓ₂ := fun heq =>
    hT.isOutTree.disjoint_reaches_of_ne_children ha₁ ha₂ hne hq₁ℓ₁ (heq ▸ hq₂ℓ₂)
  have hm₁ : ℓ₁ ∈ (T.subtree v).leaves :=
    mem_subtree_leaves.mpr ⟨hℓ₁, reaches_trans (reaches_of_arc ha₁) hq₁ℓ₁⟩
  have hm₂ : ℓ₂ ∈ (T.subtree v).leaves :=
    mem_subtree_leaves.mpr ⟨hℓ₂, reaches_trans (reaches_of_arc ha₂) hq₂ℓ₂⟩
  exact Finset.one_lt_card.mpr ⟨ℓ₁, hm₁, ℓ₂, hm₂, hℓne⟩

/-- Every phylogenetic tree has at least `2` leaves. -/
theorem IsTree.two_le_card_leaves {T : FinDigraph V} (hT : T.IsTree) : 2 ≤ T.leaves.card := by
  have hr := T.root_mem_verts hT.isNetwork.isRooted
  have hnl : T.root hT.isNetwork.isRooted ∉ T.leaves := by
    intro hl
    have := (mem_leaves.mp hl).2
    have := hT.isNetwork.root_outDeg
    omega
  have hsub : (T.subtree (T.root hT.isNetwork.isRooted)).leaves ⊆ T.leaves := fun ℓ h =>
    (mem_subtree_leaves.mp h).1
  exact (hT.two_le_card_subtree_leaves hr hnl).trans (Finset.card_le_card hsub)

/-- `addRoot` preserves acyclicity. -/
theorem addRoot_isDAG {D : FinDigraph V} (hD : D.IsDAG) (ρ : V) (hρ : ρ ∉ D.verts)
    (hR : D.IsRooted) : (D.addRoot ρ hρ hR).IsDAG := by
  refine ⟨⟨ρ, by rw [addRoot_verts]; exact Finset.mem_insert_self _ _⟩, fun v hv => ?_⟩
  have hno_in_ρ : ∀ u, (u, ρ) ∉ (D.addRoot ρ hρ hR).arcs := by
    intro u hu
    rw [addRoot_arcs] at hu
    rcases Finset.mem_insert.mp hu with h1 | h2
    · cases h1; exact hρ (D.root_mem_verts hR)
    · exact hρ (D.snd_mem_verts h2)
  have hstep : ∀ {a b}, Relation.TransGen (D.addRoot ρ hρ hR).toDigraph.Adj a b →
      b ≠ ρ ∧ (a ≠ ρ → Relation.TransGen D.toDigraph.Adj a b) := by
    intro a b hab
    induction hab with
    | single h =>
      refine ⟨fun hb => hno_in_ρ _ (hb ▸ h), fun ha => ?_⟩
      rw [toDigraph_adj, addRoot_arcs] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · cases h1; exact absurd rfl ha
      · exact Relation.TransGen.single h2
    | tail _ h ih =>
      refine ⟨fun hb => hno_in_ρ _ (hb ▸ h), fun ha => ?_⟩
      rw [toDigraph_adj, addRoot_arcs] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · cases h1; exact absurd rfl ih.1
      · exact (ih.2 ha).tail h2
  have ⟨hvne, htr⟩ := hstep hv
  exact hD.acyclic v (htr hvne)

/-- `addRoot` has `inDeg = 0` at `ρ`. -/
theorem addRoot_inDeg_root {D : FinDigraph V} (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted) :
    (D.addRoot ρ hρ hR).inDeg ρ = 0 := by
  rw [inDeg_eq_zero_iff]
  intro u hu
  rw [addRoot_arcs] at hu
  rcases Finset.mem_insert.mp hu with h1 | h2
  · cases h1; exact hρ (D.root_mem_verts hR)
  · exact hρ (D.snd_mem_verts h2)

/-- `addRoot` is rooted at `ρ`. -/
theorem addRoot_isRooted {D : FinDigraph V} (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted) :
    (D.addRoot ρ hρ hR).IsRooted := by
  refine ⟨ρ, ⟨by rw [addRoot_verts]; exact Finset.mem_insert_self _ _,
      addRoot_inDeg_root ρ hρ hR⟩, fun r ⟨hrv, hrin⟩ => ?_⟩
  rw [addRoot_verts] at hrv
  rcases Finset.mem_insert.mp hrv with rfl | hrD
  · rfl
  · exfalso
    by_cases hrr : r = D.root hR
    · subst hrr
      exact (inDeg_eq_zero_iff.mp hrin) ρ (by rw [addRoot_arcs]; exact Finset.mem_insert_self _ _)
    · have h0 : D.inDeg r = 0 := by
        rw [inDeg_eq_zero_iff]
        intro u hu
        exact (inDeg_eq_zero_iff.mp hrin) u
          (by rw [addRoot_arcs]; exact Finset.mem_insert_of_mem hu)
      exact hrr (D.eq_root_of_isRoot hR ⟨hrD, h0⟩)

/-- The unique root of `D.addRoot ρ hρ hR` is `ρ`. -/
theorem addRoot_root_eq {D : FinDigraph V} (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted) :
    (D.addRoot ρ hρ hR).root (addRoot_isRooted ρ hρ hR) = ρ :=
  ((D.addRoot ρ hρ hR).eq_root_of_isRoot (addRoot_isRooted ρ hρ hR)
    ⟨by rw [addRoot_verts]; exact Finset.mem_insert_self _ _, addRoot_inDeg_root ρ hρ hR⟩).symm

/-- For every vertex `v ∈ D.verts`, `outNeighbors` is unchanged by `addRoot`. -/
theorem addRoot_outNeighbors_of_mem {D : FinDigraph V} (ρ : V) (hρ : ρ ∉ D.verts)
    (hR : D.IsRooted) {v : V} (hv : v ∈ D.verts) :
    (D.addRoot ρ hρ hR).outNeighbors v = D.outNeighbors v := by
  ext w
  rw [mem_outNeighbors, mem_outNeighbors, addRoot_arcs, Finset.mem_insert, Prod.mk.injEq]
  exact ⟨fun h => h.resolve_left (fun ⟨h1, _⟩ => hρ (h1 ▸ hv)), Or.inr⟩

/-- The out-neighbors of `ρ` in `D.addRoot ρ hρ hR` are `{D.root hR}`. -/
theorem addRoot_outNeighbors_root {D : FinDigraph V} (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted) :
    (D.addRoot ρ hρ hR).outNeighbors ρ = {D.root hR} := by
  ext w
  rw [mem_outNeighbors, addRoot_arcs, Finset.mem_insert, Prod.mk.injEq, Finset.mem_singleton]
  exact ⟨fun h => by
      rcases h with ⟨_, rfl⟩ | h2
      · rfl
      · exact absurd (D.fst_mem_verts h2) hρ,
    fun h => Or.inl ⟨rfl, h⟩⟩

/-- `addRoot` preserves the leaf set of `D`. -/
theorem addRoot_leaves {D : FinDigraph V} (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted) :
    (D.addRoot ρ hρ hR).leaves = D.leaves := by
  ext v
  rw [mem_leaves, mem_leaves, addRoot_verts, Finset.mem_insert]
  constructor
  · rintro ⟨hvρ | hv, hout⟩
    · subst hvρ
      have h1 : (D.addRoot v hρ hR).outDeg v = 1 := by
        rw [outDeg_eq_card_outNeighbors, addRoot_outNeighbors_root, Finset.card_singleton]
      omega
    · refine ⟨hv, ?_⟩
      rw [outDeg_eq_card_outNeighbors, addRoot_outNeighbors_of_mem ρ hρ hR hv] at hout
      exact hout
  · rintro ⟨hv, hout⟩
    refine ⟨Or.inr hv, ?_⟩
    rw [outDeg_eq_card_outNeighbors, addRoot_outNeighbors_of_mem ρ hρ hR hv]
    exact hout

/-- `addRoot` preserves out-trees. -/
theorem addRoot_isOutTree {D : FinDigraph V} (hD : D.IsOutTree) (ρ : V) (hρ : ρ ∉ D.verts) :
    (D.addRoot ρ hρ hD.isRooted).IsOutTree := by
  refine ⟨addRoot_isDAG hD.isDAG ρ hρ hD.isRooted, addRoot_isRooted ρ hρ hD.isRooted,
    fun v hv => ?_⟩
  rw [addRoot_verts] at hv
  rcases Finset.mem_insert.mp hv with rfl | hvD
  · rw [addRoot_inDeg_root]; exact Nat.zero_le 1
  · by_cases hvr : v = D.root hD.isRooted
    · subst hvr
      have hne : (D.addRoot ρ hρ hD.isRooted).inNeighbors (D.root hD.isRooted) = {ρ} := by
        ext u
        rw [mem_inNeighbors, addRoot_arcs, Finset.mem_insert, Prod.mk.injEq, Finset.mem_singleton]
        exact ⟨fun h => by
            rcases h with ⟨rfl, _⟩ | h2
            · rfl
            · exact absurd h2 (inDeg_eq_zero_iff.mp (D.inDeg_root hD.isRooted) u),
          fun h => Or.inl ⟨h, rfl⟩⟩
      rw [inDeg_eq_card_inNeighbors, hne, Finset.card_singleton]
    · have hne : (D.addRoot ρ hρ hD.isRooted).inNeighbors v = D.inNeighbors v := by
        ext u
        rw [mem_inNeighbors, mem_inNeighbors, addRoot_arcs, Finset.mem_insert, Prod.mk.injEq]
        exact ⟨fun h => h.resolve_left (fun ⟨_, h2⟩ => hvr h2), Or.inr⟩
      rw [inDeg_eq_card_inNeighbors, hne]
      exact hD.inDeg_le_one v hvD

/-- For `v ∈ D.verts`, `inDeg` in `addRoot` is unchanged if `v ≠ root D` and `1` at `root D`. -/
theorem addRoot_inDeg_of_mem {D : FinDigraph V} (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted)
    {v : V} (hv : v ∈ D.verts) :
    (D.addRoot ρ hρ hR).inDeg v = if v = D.root hR then 1 else D.inDeg v := by
  split_ifs with hvr
  · subst hvr
    have hne : (D.addRoot ρ hρ hR).inNeighbors (D.root hR) = {ρ} := by
      ext u
      rw [mem_inNeighbors, addRoot_arcs, Finset.mem_insert, Prod.mk.injEq, Finset.mem_singleton]
      exact ⟨fun h => by
          rcases h with ⟨rfl, _⟩ | h2
          · rfl
          · exact absurd h2 (inDeg_eq_zero_iff.mp (D.inDeg_root hR) u),
        fun h => Or.inl ⟨h, rfl⟩⟩
    rw [inDeg_eq_card_inNeighbors, hne, Finset.card_singleton]
  · have hne : (D.addRoot ρ hρ hR).inNeighbors v = D.inNeighbors v := by
      ext u
      rw [mem_inNeighbors, mem_inNeighbors, addRoot_arcs, Finset.mem_insert, Prod.mk.injEq]
      exact ⟨fun h => h.resolve_left (fun ⟨_, h2⟩ => hvr h2), Or.inr⟩
    rw [inDeg_eq_card_inNeighbors, hne]; rfl

end NetworkLemmas

end FinDigraph

/-! ### `BinNetSetup` Basic Properties -/

section BinNetSetupLemmas

variable {V : Type*} [DecidableEq V]

/-- For a `BinNetSetup`, `N` is a DAG. -/
theorem BinNetSetup.N_isDAG (setup : BinNetSetup V) : setup.N.IsDAG :=
  addRoot_isDAG setup.NStar_net.isDAG setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted

/-- `setup.N` is rooted at `setup.rhoN`. -/
theorem BinNetSetup.N_isRooted (setup : BinNetSetup V) : setup.N.IsRooted :=
  addRoot_isRooted setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted

/-- `setup.T` is an out-tree. -/
theorem BinNetSetup.T_isOutTree (setup : BinNetSetup V) : setup.T.IsOutTree :=
  addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem

/-- `L(T) = L(N)` in a `BinNetSetup`. -/
theorem BinNetSetup.leaves_T_eq_N (setup : BinNetSetup V) : setup.T.leaves = setup.N.leaves := by
  rw [BinNetSetup.T_eq_addRoot, BinNetSetup.N_eq_addRoot, addRoot_leaves, addRoot_leaves,
    setup.leaves_eq]

/-- In a `BinNetSetup`, every non-root vertex `v` of `N` has `(inDeg, outDeg)` in
`{(1, 0), (1, 2), (2, 1)}`. -/
theorem BinNetSetup.N_nonroot_binary (setup : BinNetSetup V) {v : V} (hv : v ∈ setup.N.verts)
    (hne : v ≠ setup.rhoN) :
    (setup.N.inDeg v = 1 ∧ (setup.N.outDeg v = 0 ∨ setup.N.outDeg v = 2)) ∨
    (setup.N.inDeg v = 2 ∧ setup.N.outDeg v = 1) := by
  have hvS : v ∈ setup.NStar.verts := by
    rw [BinNetSetup.N_eq_addRoot, addRoot_verts] at hv
    exact (Finset.mem_insert.mp hv).resolve_left hne
  have hin : setup.N.inDeg v = if v = setup.NStar.root setup.NStar_net.isRooted then 1
      else setup.NStar.inDeg v :=
    addRoot_inDeg_of_mem setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted hvS
  have hout : setup.N.outDeg v = setup.NStar.outDeg v := by
    rw [outDeg_eq_card_outNeighbors, BinNetSetup.N_eq_addRoot,
      addRoot_outNeighbors_of_mem _ _ _ hvS]; rfl
  have hout_le : setup.NStar.outDeg v ≤ 2 :=
    (outDeg_le_maxOutDeg hvS).trans setup.NStar_bin.maxOutDeg_le
  have hin_le : setup.NStar.inDeg v ≤ 2 :=
    (inDeg_le_maxInDeg hvS).trans setup.NStar_bin.maxInDeg_le
  by_cases hvr : v = setup.NStar.root setup.NStar_net.isRooted
  · subst hvr
    left
    simp only [↓reduceIte] at hin
    have hge := setup.NStar_net.root_outDeg
    exact ⟨hin, Or.inr (by omega)⟩
  · simp only [hvr, ↓reduceIte] at hin
    rw [hin, hout]
    rcases setup.NStar_net.nonroot_deg v hvS hvr with ⟨h1, hne1⟩ | ⟨h1, hne1⟩
    · left; exact ⟨h1, by omega⟩
    · right
      have hne0 : setup.NStar.inDeg v ≠ 0 := fun h0 =>
        hvr (setup.NStar.eq_root_of_isRoot setup.NStar_net.isRooted ⟨hvS, h0⟩)
      exact ⟨by omega, h1⟩

end BinNetSetupLemmas

/-! ### Directed Path Lemmas -/

section DirPathNoDec

variable {V : Type*}

/-- `P.firstArc ∈ D.arcs`. -/
theorem DirPath.firstArc_mem_arcs {D : FinDigraph V} (P : DirPath D) :
    P.firstArc ∈ D.arcs :=
  List.isChain_iff_getElem.mp P.chain_arcs 0 (by have := P.two_le_length; omega)

/-- The tail of `P.firstArc` is `P.first`. -/
@[simp]
theorem DirPath.firstArc_fst {D : FinDigraph V} (P : DirPath D) : P.firstArc.1 = P.first := rfl

private theorem mem_verts_of_isChain {D : FinDigraph V} :
    ∀ {l : List V}, 2 ≤ l.length → l.IsChain (fun a b => (a, b) ∈ D.arcs) →
      ∀ {x}, x ∈ l → x ∈ D.verts
  | [], hlen, _, _, _ => by simp at hlen
  | [_], hlen, _, _, _ => by simp at hlen
  | [a, b], _, hc, x, hx => by
    rw [List.isChain_cons_cons] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact D.fst_mem_verts hc.1
    · exact D.snd_mem_verts hc.1
  | a :: b :: c :: t, _, hc, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact D.fst_mem_verts hc.1
    · exact mem_verts_of_isChain (by simp) hc.2 hx'

/-- Every vertex in `P.verts` belongs to `D.verts`. -/
theorem DirPath.mem_verts_of_mem {D : FinDigraph V} {P : DirPath D} {v : V} (hv : v ∈ P.verts) :
    v ∈ D.verts :=
  mem_verts_of_isChain P.two_le_length P.chain_arcs hv

/-- `P.first ∈ D.verts`. -/
theorem DirPath.first_mem_verts {D : FinDigraph V} (P : DirPath D) : P.first ∈ D.verts :=
  P.mem_verts_of_mem (List.getElem_mem _)

/-- `P.last ∈ D.verts`. -/
theorem DirPath.last_mem_verts {D : FinDigraph V} (P : DirPath D) : P.last ∈ D.verts :=
  P.mem_verts_of_mem (List.getElem_mem _)

/-- Every index along `P.verts` reaches every later index along `P.verts` in `D`. -/
theorem DirPath.reaches_of_idx_le {D : FinDigraph V} (P : DirPath D) {i j : ℕ}
    (hi : i < P.verts.length) (hj : j < P.verts.length) (hij : i ≤ j) :
    D.Reaches P.verts[i] P.verts[j] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact reaches_refl (P.mem_verts_of_mem (List.getElem_mem hi))
  | succ k ih =>
    have hstep : (P.verts[i + k]'(by omega), P.verts[i + k + 1]'hj) ∈ D.arcs :=
      List.isChain_iff_getElem.mp P.chain_arcs (i + k) (by omega)
    exact reaches_trans (ih (by omega) (by omega)) (reaches_of_arc hstep)

/-- `P.first` strictly reaches `P.last` in a DAG `D`. -/
theorem DirPath.strictReaches_first_last {D : FinDigraph V} (hD : D.IsDAG) (P : DirPath D) :
    D.StrictReaches P.first P.last := by
  have h1 : (P.verts[0]'(by have := P.two_le_length; omega),
      P.verts[1]'(by have := P.two_le_length; omega)) ∈ D.arcs := P.firstArc_mem_arcs
  have h2 : D.Reaches (P.verts[1]'(by have := P.two_le_length; omega)) P.last :=
    P.reaches_of_idx_le (by have := P.two_le_length; omega) (by have := P.two_le_length; omega)
      (by have := P.two_le_length; omega)
  exact hD.strictReaches_of_strict_reaches (strictReaches_of_arc h1) h2

/-- `P.firstArc.2` reaches `P.last` in `D`. -/
theorem DirPath.reaches_firstArc_snd_last {D : FinDigraph V} (P : DirPath D) :
    D.Reaches P.firstArc.2 P.last :=
  P.reaches_of_idx_le (by have := P.two_le_length; omega) (by have := P.two_le_length; omega)
    (by have := P.two_le_length; omega)

/-- In a DAG, the vertex list of every `DirPath` is duplicate-free (`Nodup`). -/
theorem DirPath.nodup_of_isDAG {D : FinDigraph V} (hD : D.IsDAG) (P : DirPath D) :
    P.verts.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  by_contra hne
  have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
  rcases lt_or_gt_of_ne hval with hij | hji
  · have hstep : (P.verts[i.1], P.verts[i.1 + 1]'(by omega)) ∈ D.arcs :=
      List.isChain_iff_getElem.mp P.chain_arcs i.1 (by omega)
    have hrest := P.reaches_of_idx_le (i := i.1 + 1) (j := j.1) (by omega) j.2 (by omega)
    have hst := hD.strictReaches_of_strict_reaches (strictReaches_of_arc hstep) hrest
    exact hst.ne heq
  · have hstep : (P.verts[j.1], P.verts[j.1 + 1]'(by omega)) ∈ D.arcs :=
      List.isChain_iff_getElem.mp P.chain_arcs j.1 (by omega)
    have hrest := P.reaches_of_idx_le (i := j.1 + 1) (j := i.1) (by omega) i.2 (by omega)
    have hst := hD.strictReaches_of_strict_reaches (strictReaches_of_arc hstep) hrest
    exact hst.ne heq.symm

/-- Every strict reachability in a DAG is witnessed by a `DirPath`. -/
theorem FinDigraph.IsDAG.exists_dirPath_of_strictReaches {D : FinDigraph V} (hD : D.IsDAG) {u v : V}
    (h : D.StrictReaches u v) : ∃ P : DirPath D, P.first = u ∧ P.last = v := by
  have ht := hD.strictReaches_iff_transGen.mp h
  clear h
  induction ht with
  | single hab =>
    exact ⟨DirPath.single hab, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨P, hP1, hP2⟩ := ih
    refine ⟨⟨P.verts ++ [c], by have := P.two_le_length; simp; omega, ?_⟩, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hi' : i + 1 < P.verts.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi']
        exact List.isChain_iff_getElem.mp P.chain_arcs i hi'
      · have hieq : i = P.verts.length - 1 := by omega
        have hlen := P.two_le_length
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hsub : i + 1 - P.verts.length = 0 := by omega
        simp only [hsub, List.getElem_singleton]
        have hlast : P.verts[i]'(by omega) = P.last := by simp [DirPath.last_eq_getElem, hieq]
        rwa [hlast, hP2]
    · simp only [DirPath.first_eq_getElem]
      rw [List.getElem_append_left (by have := P.two_le_length; omega)]
      exact hP1
    · simp [DirPath.last_eq_getElem]

/-- The first vertex of `DirPath.single h` is `u`. -/
@[simp] theorem DirPath.first_single {D : FinDigraph V} {u v : V} (h : (u, v) ∈ D.arcs) :
    (DirPath.single h).first = u := rfl

/-- The last vertex of `DirPath.single h` is `v`. -/
@[simp] theorem DirPath.last_single {D : FinDigraph V} {u v : V} (h : (u, v) ∈ D.arcs) :
    (DirPath.single h).last = v := rfl

/-- The first arc of `DirPath.single h` is `(u, v)`. -/
@[simp] theorem DirPath.firstArc_single {D : FinDigraph V} {u v : V} (h : (u, v) ∈ D.arcs) :
    (DirPath.single h).firstArc = (u, v) := rfl

/-- The first vertex of `P.cons u hu` is `u`. -/
@[simp] theorem DirPath.first_cons {D : FinDigraph V} (u : V) (P : DirPath D)
    (hu : (u, P.first) ∈ D.arcs) : (P.cons u hu).first = u := rfl

/-- The first arc of `P.cons u hu` is `(u, P.first)`. -/
@[simp] theorem DirPath.firstArc_cons {D : FinDigraph V} (u : V) (P : DirPath D)
    (hu : (u, P.first) ∈ D.arcs) : (P.cons u hu).firstArc = (u, P.first) := rfl

/-- The last vertex of `P.cons u hu` is `P.last`. -/
@[simp] theorem DirPath.last_cons {D : FinDigraph V} (u : V) (P : DirPath D)
    (hu : (u, P.first) ∈ D.arcs) : (P.cons u hu).last = P.last := by
  rcases P with ⟨verts, hlen, hch⟩
  cases verts with
  | nil => simp at hlen
  | cons a t => simp [last, cons]

/-- The first vertex of `P.tailPath h` is `P.firstArc.2`. -/
@[simp] theorem DirPath.first_tailPath {D : FinDigraph V} (P : DirPath D)
    (h : 3 ≤ P.verts.length) : (P.tailPath h).first = P.firstArc.2 := by
  cases hv : P.verts with
  | nil => simp [hv] at h
  | cons a t =>
    cases t with
    | nil => simp [hv] at h
    | cons b t' => simp [tailPath, first, firstArc, hv]

/-- The last vertex of `P.tailPath h` is `P.last`. -/
@[simp] theorem DirPath.last_tailPath {D : FinDigraph V} (P : DirPath D)
    (h : 3 ≤ P.verts.length) : (P.tailPath h).last = P.last := by
  cases hv : P.verts with
  | nil => simp [hv] at h
  | cons a t =>
    cases t with
    | nil => simp [hv] at h
    | cons b t' =>
      simp only [tailPath, last, hv, List.tail_cons, List.length_cons]
      simp

/-- If `P.verts.length = 2`, then `P.last = P.firstArc.2`. -/
theorem DirPath.last_eq_firstArc_snd_of_length_two {D : FinDigraph V} (P : DirPath D)
    (h : P.verts.length = 2) : P.last = P.firstArc.2 := by
  simp [last, firstArc, h]

/-- If `P.last ≠ P.firstArc.2`, then `3 ≤ P.verts.length`. -/
theorem DirPath.three_le_length_of_last_ne {D : FinDigraph V} (P : DirPath D)
    (h : P.last ≠ P.firstArc.2) : 3 ≤ P.verts.length := by
  have h2 := P.two_le_length
  by_contra hlt
  have heq : P.verts.length = 2 := by omega
  exact h (P.last_eq_firstArc_snd_of_length_two heq)

/-- If `D` is a DAG and `P.last = P.firstArc.2`, then `P.verts.length = 2`. -/
theorem DirPath.length_eq_two_of_last_eq {D : FinDigraph V} (hD : D.IsDAG) (P : DirPath D)
    (h : P.last = P.firstArc.2) : P.verts.length = 2 := by
  have hnd := P.nodup_of_isDAG hD
  have h2 := P.two_le_length
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp h
  omega

end DirPathNoDec

section DirPathDecAndForest

variable {V : Type*} [DecidableEq V]

/-- Every arc of `P.arcSet` belongs to `D.arcs`. -/
theorem DirPath.mem_arcs_of_mem_arcSet {D : FinDigraph V} {P : DirPath D} {e : V × V}
    (he : e ∈ P.arcSet) : e ∈ D.arcs := by
  have h1 : ∀ {l : List V}, l.IsChain (fun u v => (u, v) ∈ D.arcs) →
      ∀ {u v}, (u, v) ∈ l.zip l.tail → (u, v) ∈ D.arcs := by
    intro l hc
    induction l with
    | nil => intro _ _ h; simp at h
    | cons a t ih =>
      cases t with
      | nil => intro _ _ h; simp at h
      | cons b t' =>
        rw [List.isChain_cons_cons] at hc
        intro u v h
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h'
        · exact hc.1
        · exact ih hc.2 h'
  exact h1 P.chain_arcs (List.mem_toFinset.mp he)

/-- `P.firstArc` belongs to `P.arcSet`. -/
theorem DirPath.firstArc_mem_arcSet {D : FinDigraph V} (P : DirPath D) :
    P.firstArc ∈ P.arcSet := by
  rw [arcSet, List.mem_toFinset, arcList]
  cases hv : P.verts with
  | nil => have := P.two_le_length; simp [hv] at this
  | cons a t =>
    cases t with
    | nil => have := P.two_le_length; simp [hv] at this
    | cons b t' => simp [firstArc, hv]

/-- For every arc `e ∈ P.arcSet`, `P.firstArc.2` reaches `e.2` in `D`. -/
theorem DirPath.reaches_firstArc_snd_of_mem_arcSet {D : FinDigraph V} (P : DirPath D) {e : V × V}
    (he : e ∈ P.arcSet) : D.Reaches P.firstArc.2 e.2 := by
  rw [arcSet, List.mem_toFinset, arcList] at he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
  simp only [List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)] at hk
  simp only [List.getElem_zip, List.getElem_tail] at hget
  have h2 : e.2 = P.verts[k + 1]'(by omega) := by rw [← hget]
  rw [h2]
  exact P.reaches_of_idx_le (by have := P.two_le_length; omega) (by omega) (by omega)

/-- For every arc `e ∈ P.arcSet`, `P.first` reaches `e.1` and `e.2` reaches `P.last`. -/
theorem DirPath.reaches_of_mem_arcSet {D : FinDigraph V} (P : DirPath D) {e : V × V}
    (he : e ∈ P.arcSet) : D.Reaches P.first e.1 ∧ D.Reaches e.2 P.last := by
  rw [arcSet, List.mem_toFinset, arcList] at he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
  simp only [List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)] at hk
  simp only [List.getElem_zip, List.getElem_tail] at hget
  have h1 : e.1 = P.verts[k]'(by omega) := by rw [← hget]
  have h2 : e.2 = P.verts[k + 1]'(by omega) := by rw [← hget]
  rw [h1, h2]
  exact ⟨P.reaches_of_idx_le (by have := P.two_le_length; omega) (by omega) (Nat.zero_le _),
    P.reaches_of_idx_le (by omega) (by have := P.two_le_length; omega) (by omega)⟩

/-- The arc set of `DirPath.single h` is `{(u, v)}`. -/
@[simp] theorem DirPath.arcSet_single {D : FinDigraph V} {u v : V} (h : (u, v) ∈ D.arcs) :
    (DirPath.single h).arcSet = {(u, v)} := by
  simp [arcSet, arcList, single]

/-- The arc set of `P.cons u hu` inserts `(u, P.first)` into `P.arcSet`. -/
theorem DirPath.arcSet_cons {D : FinDigraph V} (u : V) (P : DirPath D)
    (hu : (u, P.first) ∈ D.arcs) : (P.cons u hu).arcSet = insert (u, P.first) P.arcSet := by
  cases hv : P.verts with
  | nil => have := P.two_le_length; simp [hv] at this
  | cons a t =>
    have hfirst : P.first = a := by simp [first, hv]
    simp [arcSet, arcList, cons, hv, hfirst]

/-- The arc set of `P.tailPath h` is a subset of `P.arcSet`. -/
theorem DirPath.arcSet_tailPath_subset {D : FinDigraph V} (P : DirPath D)
    (h : 3 ≤ P.verts.length) : (P.tailPath h).arcSet ⊆ P.arcSet := by
  cases hv : P.verts with
  | nil => simp [hv] at h
  | cons a t =>
    cases t with
    | nil => simp [hv] at h
    | cons b t' =>
      intro e he
      simp only [arcSet, arcList, tailPath, hv, List.tail_cons, List.zip_cons_cons,
        List.toFinset_cons, Finset.mem_insert] at he ⊢
      exact Or.inr he

/-- `forestBelow T S` is a downward-closed subforest of `T`. -/
theorem forestBelow_isDownwardClosedSubforest {T : FinDigraph V} (S : Finset (V × V)) :
    IsDownwardClosedSubforest T (forestBelow T S) := by
  refine ⟨⟨fun v hv => ?_, fun e he => (mem_forestBelow_arcs.mp he).1⟩, fun v hv => ?_, ?_⟩
  · obtain ⟨e, he, rfl | rfl⟩ := mem_forestBelow_verts.mp hv
    · exact T.fst_mem_verts (mem_forestBelow_arcs.mp he).1
    · exact T.snd_mem_verts (mem_forestBelow_arcs.mp he).1
  · obtain ⟨e, he, h1 | h2⟩ := mem_forestBelow_verts.mp hv
    · have : 0 < (forestBelow T S).outDeg v := by
        rw [outDeg, Finset.card_pos]
        exact ⟨e.2, mem_outNeighbors.mpr (h1 ▸ he)⟩
      unfold deg; omega
    · have : 0 < (forestBelow T S).inDeg v := by
        rw [inDeg, Finset.card_pos]
        exact ⟨e.1, mem_inNeighbors.mpr (h2 ▸ he)⟩
      unfold deg; omega
  · intro a ha b hb hab
    obtain ⟨_, haS | ⟨s, hsS, hsa⟩⟩ := mem_forestBelow_arcs.mp ha
    · exact mem_forestBelow_arcs.mpr ⟨hb, Or.inr ⟨a, haS, hab⟩⟩
    · exact mem_forestBelow_arcs.mpr ⟨hb, Or.inr ⟨s, hsS,
        reaches_trans hsa (reaches_trans (reaches_of_arc (mem_forestBelow_arcs.mp ha).1) hab)⟩⟩

/-- In an out-tree `T`, any downward-closed subforest `F` equals `forestBelow T (topArcs F)`. -/
theorem eq_forestBelow_topArcs {T F : FinDigraph V} (hT : T.IsOutTree)
    (hF : IsDownwardClosedSubforest T F) : F = forestBelow T (topArcs F) := by
  have harcs : F.arcs = (forestBelow T (topArcs F)).arcs := by
    ext e
    rw [mem_forestBelow_arcs]
    constructor
    · intro he
      refine ⟨hF.isSubdigraph.arcs_subset he, ?_⟩
      have hup : ∀ (x : V) (y : V), (x, y) ∈ F.arcs →
          (x, y) ∈ topArcs F ∨ ∃ s ∈ topArcs F, T.Reaches s.2 x := by
        intro x
        induction x using hT.isDAG.wf_strictReaches.induction with
        | h x ih =>
          intro y ha
          by_cases hx0 : F.inDeg x = 0
          · left; exact Finset.mem_filter.mpr ⟨ha, hx0⟩
          · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hx0)
            have hpx : (p, x) ∈ F.arcs := mem_inNeighbors.mp hp
            have hpxT : (p, x) ∈ T.arcs := hF.isSubdigraph.arcs_subset hpx
            rcases ih p (strictReaches_of_arc hpxT) x hpx with htop | ⟨s, hs, hsp⟩
            · right; exact ⟨(p, x), htop, reaches_refl (T.snd_mem_verts hpxT)⟩
            · right; exact ⟨s, hs, reaches_trans hsp (reaches_of_arc hpxT)⟩
      exact hup e.1 e.2 he
    · rintro ⟨heT, hetop | ⟨a, hatop, hae⟩⟩
      · exact (Finset.mem_filter.mp hetop).1
      · exact hF.downward_closed a (Finset.mem_filter.mp hatop).1 e heT hae
  ext v
  · rw [mem_forestBelow_verts, ← harcs]
    constructor
    · intro hv
      have hdeg := hF.no_isolated v hv
      unfold deg at hdeg
      by_cases h1 : 0 < F.inDeg v
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
        exact ⟨(u, v), mem_inNeighbors.mp hu, Or.inr rfl⟩
      · have h2 : 0 < F.outDeg v := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp h2
        exact ⟨(v, w), mem_outNeighbors.mp hw, Or.inl rfl⟩
    · rintro ⟨e, he, rfl | rfl⟩
      · exact F.fst_mem_verts he
      · exact F.snd_mem_verts he
  · rw [harcs]

/-- For a downward-closed subforest `F` of `T`, `L(F) = ⋃_{(x,y) ∈ S} L(T_y)`. -/
theorem leaves_forestBelow_eq_biUnion {T : FinDigraph V} (hT : T.IsOutTree)
    {S : Finset (V × V)} (hS : S ⊆ T.arcs) :
    (forestBelow T S).leaves = S.biUnion fun a => (T.subtree a.2).leaves := by
  ext ℓ
  rw [mem_leaves, Finset.mem_biUnion]
  constructor
  · rintro ⟨hℓv, hℓout⟩
    obtain ⟨e, he, h1 | h2⟩ := mem_forestBelow_verts.mp hℓv
    · exfalso; exact (outDeg_eq_zero_iff.mp hℓout) e.2 (h1 ▸ he)
    · have heT := (mem_forestBelow_arcs.mp he).1
      have hℓT : ℓ ∈ T.leaves := by
        rw [mem_leaves]
        refine ⟨h2 ▸ T.snd_mem_verts heT, outDeg_eq_zero_iff.mpr fun w hℓw => ?_⟩
        have hF := forestBelow_isDownwardClosedSubforest (T := T) S
        have hmem : (ℓ, w) ∈ (forestBelow T S).arcs :=
          hF.downward_closed e he (ℓ, w) hℓw (h2 ▸ reaches_refl (T.snd_mem_verts heT))
        exact (outDeg_eq_zero_iff.mp hℓout) w hmem
      rcases (mem_forestBelow_arcs.mp he).2 with heS | ⟨a, haS, hae⟩
      · exact ⟨e, heS, mem_subtree_leaves.mpr ⟨hℓT, h2 ▸ reaches_refl (T.snd_mem_verts heT)⟩⟩
      · exact ⟨a, haS, mem_subtree_leaves.mpr ⟨hℓT,
          h2 ▸ reaches_trans hae (reaches_of_arc heT)⟩⟩
  · rintro ⟨a, haS, hℓa⟩
    obtain ⟨hℓT, haℓ⟩ := mem_subtree_leaves.mp hℓa
    have hℓv : ℓ ∈ (forestBelow T S).verts := by
      by_cases heq : a.2 = ℓ
      · exact mem_forestBelow_verts.mpr ⟨a, mem_forestBelow_arcs.mpr ⟨hS haS, Or.inl haS⟩,
          Or.inr heq⟩
      · obtain ⟨w, haw, hwℓ⟩ := (strictReaches_iff_exists_reaches_arc hT.isDAG).mp ⟨haℓ, heq⟩
        exact mem_forestBelow_verts.mpr ⟨(w, ℓ),
          mem_forestBelow_arcs.mpr ⟨hwℓ, Or.inr ⟨a, haS, haw⟩⟩, Or.inr rfl⟩
    refine ⟨hℓv, outDeg_eq_zero_iff.mpr fun w hℓw => ?_⟩
    exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hℓT).2) w (mem_forestBelow_arcs.mp hℓw).1

/-- Characterization of `IsTopArcSetFor T S L₀` in an out-tree `T`: `S ⊆ A(T)` is an antichain
under `>_T` whose heads' subtrees cover exactly `L₀`. -/
theorem isTopArcSetFor_iff {T : FinDigraph V} (hT : T.IsOutTree) {S : Finset (V × V)}
    {L₀ : Finset V} :
    IsTopArcSetFor T S L₀ ↔
      S ⊆ T.arcs ∧
      (∀ a ∈ S, ∀ b ∈ S, ¬ T.Reaches a.2 b.1) ∧
      S.biUnion (fun a => (T.subtree a.2).leaves) = L₀ := by
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    have hFeq : F = forestBelow T (topArcs F) := eq_forestBelow_topArcs hT hF
    have hsub : topArcs F ⊆ T.arcs := fun a ha =>
      hF.isSubdigraph.arcs_subset (Finset.mem_filter.mp ha).1
    refine ⟨hsub, ?_, ?_⟩
    · intro a ha b hb hab
      have haF : a ∈ F.arcs := (Finset.mem_filter.mp ha).1
      have hb0 : F.inDeg b.1 = 0 := (Finset.mem_filter.mp hb).2
      by_cases heq : a.2 = b.1
      · exact (inDeg_eq_zero_iff.mp hb0) a.1 (heq ▸ haF)
      · obtain ⟨w, haw, hwb⟩ := (strictReaches_iff_exists_reaches_arc hT.isDAG).mp ⟨hab, heq⟩
        have hwbF : (w, b.1) ∈ F.arcs := hF.downward_closed a haF (w, b.1) hwb haw
        exact (inDeg_eq_zero_iff.mp hb0) w hwbF
    · rw [← leaves_forestBelow_eq_biUnion hT hsub, ← hFeq]
  · rintro ⟨hsub, hanti, hL⟩
    refine ⟨forestBelow T S, forestBelow_isDownwardClosedSubforest S, ?_, ?_⟩
    · ext e
      simp only [mem_topArcs, mem_forestBelow_arcs]
      constructor
      · intro heS
        refine ⟨⟨hsub heS, Or.inl heS⟩, inDeg_eq_zero_iff.mpr fun u hu => ?_⟩
        obtain ⟨huT, huS | ⟨a, haS, hau⟩⟩ := mem_forestBelow_arcs.mp hu
        · exact hanti (u, e.1) huS e heS (reaches_refl (T.snd_mem_verts huT))
        · exact hanti a haS e heS (reaches_trans hau (reaches_of_arc huT))
      · rintro ⟨⟨heT, heS | ⟨a, haS, hae⟩⟩, hin0⟩
        · exact heS
        · exfalso
          by_cases heq : a.2 = e.1
          · exact (inDeg_eq_zero_iff.mp hin0) a.1
              (heq ▸ mem_forestBelow_arcs.mpr ⟨hsub haS, Or.inl haS⟩)
          · obtain ⟨w, haw, hwe⟩ := (strictReaches_iff_exists_reaches_arc hT.isDAG).mp ⟨hae, heq⟩
            exact (inDeg_eq_zero_iff.mp hin0) w
              (mem_forestBelow_arcs.mpr ⟨hwe, Or.inr ⟨a, haS, haw⟩⟩)
    · rw [leaves_forestBelow_eq_biUnion hT hsub, hL]

/-- Heads of distinct arcs in a top-arc set of an out-tree `T` are incomparable in `T` and have
disjoint leaf sets. -/
theorem IsTopArcSetFor.disjoint_subtree_leaves {T : FinDigraph V} (hT : T.IsOutTree)
    {S : Finset (V × V)} {L₀ : Finset V} (hS : IsTopArcSetFor T S L₀)
    {a b : V × V} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    Disjoint (T.subtree a.2).leaves (T.subtree b.2).leaves := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  obtain ⟨hsub, hanti, _⟩ := (isTopArcSetFor_iff hT).mp hS
  rw [Finset.disjoint_left]
  intro ℓ hℓa hℓb
  have haℓ := (mem_subtree_leaves.mp hℓa).2
  have hbℓ := (mem_subtree_leaves.mp hℓb).2
  have ha2_ne_r : a2 ≠ T.root hT.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (T.inDeg_root hT.isRooted)) a1 (hr ▸ hsub ha)
  have hb2_ne_r : b2 ≠ T.root hT.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (T.inDeg_root hT.isRooted)) b1 (hr ▸ hsub hb)
  rcases hT.ancestors_linear haℓ hbℓ with hab | hba
  · by_cases heq : a2 = b2
    · subst heq
      have hpb := hT.eq_parent (T.snd_mem_verts (hsub hb)) hb2_ne_r (hsub hb)
      have hpa := hT.eq_parent (T.snd_mem_verts (hsub hb)) hb2_ne_r (hsub ha)
      exact hne (Prod.ext (hpa.trans hpb.symm) rfl)
    · have h1 := (hT.strictReaches_iff_reaches_parent (T.snd_mem_verts (hsub hb)) hb2_ne_r).mp
        ⟨hab, heq⟩
      rw [← hT.eq_parent (T.snd_mem_verts (hsub hb)) hb2_ne_r (hsub hb)] at h1
      exact hanti (a1, a2) ha (b1, b2) hb h1
  · by_cases heq : b2 = a2
    · subst heq
      have hpb := hT.eq_parent (T.snd_mem_verts (hsub ha)) ha2_ne_r (hsub hb)
      have hpa := hT.eq_parent (T.snd_mem_verts (hsub ha)) ha2_ne_r (hsub ha)
      exact hne (Prod.ext (hpa.trans hpb.symm) rfl)
    · have h1 := (hT.strictReaches_iff_reaches_parent (T.snd_mem_verts (hsub ha)) ha2_ne_r).mp
        ⟨hba, heq⟩
      rw [← hT.eq_parent (T.snd_mem_verts (hsub ha)) ha2_ne_r (hsub ha)] at h1
      exact hanti (b1, b2) hb (a1, a2) ha h1

end DirPathDecAndForest

end Papers.arxiv_2511_20771
