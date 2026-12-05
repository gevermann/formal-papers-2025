module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import Papers.arxiv_2506_09767.TreeShapes

import Mathlib.Tactic.Linarith
import Papers.arxiv_2506_09767.CycleNeighbors
import Papers.arxiv_2506_09767.CyclePaths

/-!
# Discharging Families, Initial Charges, and Short-Walk Attachment Helpers

Formalizes under standard Lean axioms the initial discharging definitions and structural helpers for
`D_1`-subtrees `T_u` (`u ∈ D_1`) in `C_{2ℓ}`-saturated graphs (`14 ≤ ℓ`): canonical tree roots
`rootOf`, disjoint `D_1`-subtree partitions of `D`, positive and null trees (`IsPositiveTree`,
`IsNullTree`), adjacent null-tree families `𝒵_u` (`connectedNullTrees`), initial charges
`gammaInit`, exceptional tree families `𝒢`, `ℱ`, and `𝒩` (`familyG`, `familyF`, `familyN`),
disjoint attachment counting (`|𝒵_u| + |A| ≤ g(T_u)`), and short-walk trapping lemmas.

## Main declarations

* `Papers.arxiv_2506_09767.CoreSetup.rootOf`: root vertex `r(T_u) ∈ B ∪ D_0` of `T_u`.
* `Papers.arxiv_2506_09767.CoreSetup.IsPositiveTree`,
  `Papers.arxiv_2506_09767.CoreSetup.IsNullTree`,
  `Papers.arxiv_2506_09767.CoreSetup.connectedNullTrees`,
  `Papers.arxiv_2506_09767.CoreSetup.gammaInit`: positive/null-tree predicates, adjacent
  null-tree finsets `𝒵_u`, and auxiliary function `γ`.
* `Papers.arxiv_2506_09767.CoreSetup.familyG`,
  `Papers.arxiv_2506_09767.CoreSetup.familyF`,
  `Papers.arxiv_2506_09767.CoreSetup.familyN`: exceptional `D_1`-tree families.
* `Papers.arxiv_2506_09767.CoreSetup.card_connectedNullTrees_add_le_subtreeGray`,
  `Papers.arxiv_2506_09767.CoreSetup.leafGrayChain_branch_root_adj`: null-tree attachment
  accounting and root-to-root gray-edge forcing via `CyclePaths`.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.2 (lines 1266–1286): `rootOf`, `IsPositiveTree`, `IsNullTree`, `connectedNullTrees`,
  `gammaInit`, `familyG`, `familyF`, `familyN`.
* Section 4.2, Lemma 4.11 setup (lines 1303–1361): `card_connectedNullTrees_add_le_subtreeGray`,
  `leafGrayChain_branch_root_adj`.

## Formalization Notes

None (the omitted `deg_G(r(T_u)) = 3` condition in the informal text defining `ℱ` at line 1284
is explicit in `familyF`, matching lines 1365 and 1393).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

namespace CoreSetup

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### 1. Roots of `D_1`-Subtrees, Root Gray Edges, and Disjoint Subtree Partitions -/

/-- The canonical root `r(T_u) ∈ B ∪ D_0` adjacent to `u ∈ D_1` (`u` itself otherwise). -/
noncomputable def rootOf (cs : CoreSetup ℓ G) (u : V) : V :=
  (cs.blackParent u).getD u

theorem rootOf_def (cs : CoreSetup ℓ G) (u : V) :
    cs.rootOf u = (cs.blackParent u).getD u := by rfl

@[simp, grind =]
theorem rootOf_apply (cs : CoreSetup ℓ G) (u : V) :
    cs.rootOf u = (cs.blackParent u).getD u := by rfl

theorem blackParent_eq_some_rootOf (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) {u : V}
    (hu : u ∈ cs.layerD 1) :
    cs.blackParent u = some (cs.rootOf u) ∧ cs.rootOf u ∈ cs.roots ∧ G.Adj u (cs.rootOf u) := by
  obtain ⟨r, hr, hbp, hadj⟩ := cs.exists_blackParent_of_mem_layerD_one hℓ hu
  have hroot : cs.rootOf u = r := by simp [rootOf, hbp]
  rw [hroot]
  exact ⟨hbp, hr, hadj⟩

theorem rootOf_mem_roots (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) {u : V} (hu : u ∈ cs.layerD 1) :
    cs.rootOf u ∈ cs.roots := (cs.blackParent_eq_some_rootOf hℓ hu).2.1

theorem adj_rootOf (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) {u : V} (hu : u ∈ cs.layerD 1) :
    G.Adj u (cs.rootOf u) := (cs.blackParent_eq_some_rootOf hℓ hu).2.2

theorem mem_blackEdges_rootOf (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) {u : V} (hu : u ∈ cs.layerD 1) :
    s(u, cs.rootOf u) ∈ cs.blackEdges :=
  cs.mem_blackEdges.mpr ⟨u, cs.rootOf u, (cs.blackParent_eq_some_rootOf hℓ hu).1, rfl⟩

theorem mem_setD_of_mem_layerD_one (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) {u : V}
    (hu : u ∈ cs.layerD 1) : u ∈ cs.setD :=
  cs.mem_setD.mpr ⟨1, ⟨le_rfl, by omega⟩, hu⟩

theorem two_le_degree_of_mem_roots (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ) {r : V}
    (hr : r ∈ cs.roots) : 2 ≤ G.degree r := by
  rcases cs.mem_roots.mp hr with hB | hD0
  · have := (cs.mem_setB.mp hB).2; rw [degCutoff_apply] at this; omega
  · exact cs.two_le_degree_of_mem_setD0 hD0

theorem one_le_epsVal_of_mem_roots (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ) {r : V}
    (hr : r ∈ cs.roots) : 1 ≤ epsVal G r := by
  have hd := cs.two_le_degree_of_mem_roots hℓ hr
  rw [epsVal_apply]; split_ifs <;> omega

theorem notMem_core_of_mem_roots (cs : CoreSetup ℓ G) {r : V} (hr : r ∈ cs.roots) :
    r ∉ cs.core := by
  rcases cs.mem_roots.mp hr with hB | hD0
  · exact (cs.mem_setB.mp hB).1
  · exact (cs.mem_setD0.mp hD0).1

theorem blackParent_eq_none_of_mem_core_or_setB (cs : CoreSetup ℓ G) {v : V}
    (hv : v ∈ cs.core ∨ v ∈ cs.setB) : cs.blackParent v = none := by
  refine cs.blackParent_eq_none_iff.mpr ⟨fun h0 ↦ ?_, fun hD ↦ ?_⟩
  · rcases hv with hM | hB
    · exact (cs.mem_setD0.mp h0).1 hM
    · exact (cs.mem_setD0.mp h0).2.2.1 hB
  · have hrem := cs.mem_remD.mp (cs.setD_subset_remD hD)
    rcases hv with hM | hB
    · exact hrem.1 hM
    · exact hrem.2.2.1 hB

theorem grayEdge_of_mem_roots_of_mem_core_union_roots (cs : CoreSetup ℓ G) {x y : V}
    (hx : x ∈ cs.roots) (hy : y ∈ cs.core ∪ cs.roots) (hadj : G.Adj x y)
    (hneq : cs.blackParent x ≠ some y) : s(x, y) ∈ cs.grayEdges := by
  rw [cs.mem_grayEdges, mem_edgeFinset]
  refine ⟨hadj, fun hb ↦ ?_⟩
  obtain ⟨v, u, hbp, he⟩ := cs.mem_blackEdges.mp hb
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hneq hbp
  · rcases mem_union.mp hy with hyM | hyR
    · rw [cs.blackParent_eq_none_of_mem_core_or_setB (Or.inl hyM)] at hbp; simp at hbp
    · rcases cs.mem_roots.mp hyR with hyB | hyD0
      · rw [cs.blackParent_eq_none_of_mem_core_or_setB (Or.inr hyB)] at hbp; simp at hbp
      · obtain ⟨m, hmM, hm_eq, _⟩ := cs.exists_blackParent_of_mem_setD0 hyD0
        rw [hm_eq] at hbp; cases Option.some.inj hbp
        exact cs.notMem_core_of_mem_roots hx hmM

theorem grayEdge_of_mem_roots (cs : CoreSetup ℓ G) {x y : V} (hx : x ∈ cs.roots)
    (hy : y ∈ cs.roots) (hadj : G.Adj x y) : s(x, y) ∈ cs.grayEdges := by
  refine cs.grayEdge_of_mem_roots_of_mem_core_union_roots hx (mem_union_right _ hy) hadj ?_
  rcases cs.mem_roots.mp hx with hxB | hxD0
  · rw [cs.blackParent_eq_none_of_mem_core_or_setB (Or.inr hxB)]; simp
  · intro hbp
    obtain ⟨m, hmM, hm_eq, _⟩ := cs.exists_blackParent_of_mem_setD0 hxD0
    rw [hm_eq] at hbp; cases Option.some.inj hbp
    exact cs.notMem_core_of_mem_roots hy hmM

theorem pos_grayDeg_of_mem_grayEdges (cs : CoreSetup ℓ G) {e : Sym2 V} (he : e ∈ cs.grayEdges)
    {v : V} (hv : v ∈ e) : 1 ≤ cs.grayDeg v := by
  rw [grayDeg_apply]
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩)

theorem card_le_grayDeg_of_forall_mem_grayEdges (cs : CoreSetup ℓ G) {y : V} {S : Finset V}
    (hS : ∀ w ∈ S, s(y, w) ∈ cs.grayEdges) : S.card ≤ cs.grayDeg y := by
  rw [grayDeg_apply]
  refine Finset.card_le_card_of_injOn (fun w ↦ s(y, w))
    (fun w hw ↦ mem_filter.mpr ⟨hS w hw, Sym2.mem_mk_left y w⟩) ?_
  intro w₁ hw₁ w₂ hw₂ heq
  have hadj₁ : G.Adj y w₁ := mem_edgeFinset.mp (cs.grayEdges_subset_edgeFinset (hS w₁ hw₁))
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact absurd h.symm hadj₁.ne

theorem eq_of_mem_subtreeVerts_layerD_one (cs : CoreSetup ℓ G) {u₁ u₂ x : V}
    (hu₁ : u₁ ∈ cs.layerD 1) (hu₂ : u₂ ∈ cs.layerD 1)
    (hx₁ : x ∈ cs.subtreeVerts u₁) (hx₂ : x ∈ cs.subtreeVerts u₂) : u₁ = u₂ := by
  have hd₁ : cs.distToRoots u₁ = 1 := (cs.mem_layerD.mp hu₁).2.2.2
  have hd₂ : cs.distToRoots u₂ = 1 := (cs.mem_layerD.mp hu₂).2.2.2
  obtain ⟨k, hk_eq⟩ : ∃ k, cs.distToRoots x = k := ⟨_, rfl⟩
  induction k generalizing x with
  | zero =>
    have := cs.distToRoots_le_of_mem_subtreeVerts hx₁; omega
  | succ k ih =>
    by_cases hxu₁ : x = u₁
    · subst x
      by_cases hxu₂ : u₁ = u₂
      · exact hxu₂
      · obtain ⟨p, hp_sub, hxpC⟩ := cs.exists_parent_mem_subtreeVerts_of_ne hx₂ hxu₂
        have hdx := cs.distToRoots_of_mem_treeChildren hxpC
        have hle := cs.distToRoots_le_of_mem_subtreeVerts hp_sub; omega
    · by_cases hxu₂ : x = u₂
      · subst x
        obtain ⟨p, hp_sub, hxpC⟩ := cs.exists_parent_mem_subtreeVerts_of_ne hx₁ hxu₁
        have hdx := cs.distToRoots_of_mem_treeChildren hxpC
        have hle := cs.distToRoots_le_of_mem_subtreeVerts hp_sub; omega
      · obtain ⟨p₁, hp₁_sub, hxp₁⟩ := cs.exists_parent_mem_subtreeVerts_of_ne hx₁ hxu₁
        obtain ⟨p₂, hp₂_sub, hxp₂⟩ := cs.exists_parent_mem_subtreeVerts_of_ne hx₂ hxu₂
        have hbp₁ := (cs.mem_treeChildren.mp hxp₁).2.2
        have hbp₂ := (cs.mem_treeChildren.mp hxp₂).2.2
        cases Option.some.inj (hbp₁.symm.trans hbp₂)
        have hdx := cs.distToRoots_of_mem_treeChildren hxp₁
        exact ih hp₁_sub hp₂_sub (by omega)

theorem subtreeVerts_disjoint_of_layerD_one (cs : CoreSetup ℓ G) :
    (cs.layerD 1 : Set V).PairwiseDisjoint cs.subtreeVerts := fun _ hu₁ _ hu₂ hne ↦
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne (cs.eq_of_mem_subtreeVerts_layerD_one hu₁ hu₂ hx₁ hx₂)

private lemma parentIter_succ_step (cs : CoreSetup ℓ G) {x y : V}
    (hxy : cs.blackParent x = some y) :
    ∀ k : ℕ, cs.parentIter (k + 1) x = cs.parentIter k y := by
  intro k; induction k with
  | zero => simp [hxy]
  | succ k ih => rw [parentIter_succ, ih, ← parentIter_succ]

private lemma parentIter_add (cs : CoreSetup ℓ G) (m k : ℕ) (x : V) :
    cs.parentIter (m + k) x = (cs.parentIter m x).bind (cs.parentIter k) := by
  induction k with
  | zero => rw [Nat.add_zero]; cases cs.parentIter m x <;> simp [parentIter_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, parentIter_succ, ih, Option.bind_assoc]
    congr 1; funext y; rw [parentIter_succ]

theorem exists_subtreeVerts_mem_of_mem_child (cs : CoreSetup ℓ G) {u v : V}
    (huD : u ∈ cs.setD) (hvC : v ∈ cs.treeChildren u) :
    cs.subtreeVerts v ⊆ cs.subtreeVerts u := fun _ hx ↦ by
  obtain ⟨heq, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion huD
  rw [heq]; exact mem_insert_of_mem (mem_biUnion.mpr ⟨v, hvC, hx⟩)

theorem subtreeVerts_trans (cs : CoreSetup ℓ G) {u w : V} (hw : w ∈ cs.subtreeVerts u) :
    cs.subtreeVerts w ⊆ cs.subtreeVerts u := fun _ hx ↦ by
  obtain ⟨huD, _, k, hk⟩ := cs.mem_subtreeVerts.mp hw
  obtain ⟨_, hxD, m, hm⟩ := cs.mem_subtreeVerts.mp hx
  refine cs.mem_subtreeVerts.mpr ⟨huD, hxD, m + k, ?_⟩
  rw [cs.parentIter_add, hm]; exact hk

theorem biUnion_layerD_one_subtreeVerts (cs : CoreSetup ℓ G) :
    (cs.layerD 1).biUnion cs.subtreeVerts = cs.setD := by
  ext x; rw [mem_biUnion]; constructor
  · rintro ⟨u, _, hxu⟩; exact (cs.mem_subtreeVerts.mp hxu).2.1
  · intro hxD
    suffices h : ∀ (d : ℕ) (z : V), z ∈ cs.setD → cs.distToRoots z = d →
        ∃ u ∈ cs.layerD 1, z ∈ cs.subtreeVerts u from h (cs.distToRoots x) x hxD rfl
    intro d; induction d with
    | zero =>
      intro z hzD hdz
      have := (cs.mem_layerD_distToRoots_of_mem_setD hzD).1.1
      omega
    | succ d ih =>
      intro z hzD hdz
      obtain ⟨⟨_, hz2⟩, hzL⟩ := cs.mem_layerD_distToRoots_of_mem_setD hzD
      by_cases hdz1 : cs.distToRoots z = 1
      · exact ⟨z, hdz1 ▸ hzL, cs.self_mem_subtreeVerts hzD⟩
      · obtain ⟨p, hpL, hbp, _⟩ :=
          cs.exists_blackParent_of_mem_layerD_ge_two (by omega) hz2 hzL
        have hdp : cs.distToRoots p = d := by
          have := (cs.mem_layerD.mp hpL).2.2.2; omega
        have hpL' : p ∈ cs.layerD d := by rwa [show cs.distToRoots z - 1 = d by omega] at hpL
        have hpD : p ∈ cs.setD := cs.mem_setD.mpr ⟨d, ⟨by omega, by omega⟩, hpL'⟩
        obtain ⟨u, hu₁, hpu⟩ := ih p hpD hdp
        obtain ⟨huD, _, k, hk⟩ := cs.mem_subtreeVerts.mp hpu
        exact ⟨u, hu₁, cs.mem_subtreeVerts.mpr
          ⟨huD, hzD, k + 1, by rw [cs.parentIter_succ_step hbp, hk]⟩⟩

theorem adj_iff_of_grayDeg_eq_zero (cs : CoreSetup ℓ G) {v p : V} (hv : v ∈ cs.setD)
    (hbp : cs.blackParent v = some p) (hg0 : cs.grayDeg v = 0) :
    ∀ z : V, G.Adj v z ↔ z = p ∨ z ∈ cs.treeChildren v := by
  intro z; refine ⟨fun hadj ↦ ?_, ?_⟩
  · have hng : s(v, z) ∉ cs.grayEdges := fun hg ↦ by
      have := cs.pos_grayDeg_of_mem_grayEdges hg (Sym2.mem_mk_left v z); omega
    have hbe : s(v, z) ∈ cs.blackEdges := by
      by_contra hnb
      exact hng (cs.mem_grayEdges.mpr ⟨mem_edgeFinset.mpr hadj, hnb⟩)
    obtain ⟨a, b, hab, he⟩ := cs.mem_blackEdges.mp hbe
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Option.some.inj (hab.symm.trans hbp))
    · right; refine cs.mem_treeChildren.mpr ⟨hv, ?_, hab⟩
      by_contra hzD
      by_cases hz0 : z ∈ cs.setD0
      · obtain ⟨m, hmM, hm_eq, _⟩ := cs.exists_blackParent_of_mem_setD0 hz0
        rw [hm_eq] at hab; cases Option.some.inj hab
        exact (cs.mem_remD.mp (cs.setD_subset_remD hv)).1 hmM
      · rw [cs.blackParent_eq_none_iff.mpr ⟨hz0, hzD⟩] at hab; simp at hab
  · rintro (rfl | hzC)
    · exact cs.adj_of_blackParent_eq_some hbp
    · exact (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hzC).2.2).symm

/-! ### 2. Positive Trees, Null Trees, Connected Null-Trees `𝒵_u`, `γ`, and Families `𝒢, ℱ, 𝒩` -/

/-- A `D_1`-subtree `T_u` (`u ∈ D_1`) is a positive tree when `0 < β(T_u)`. -/
def IsPositiveTree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  u ∈ cs.layerD 1 ∧ 0 < cs.treeBeta u

theorem isPositiveTree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsPositiveTree u = (u ∈ cs.layerD 1 ∧ 0 < cs.treeBeta u) := by rfl

@[grind =]
theorem isPositiveTree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsPositiveTree u ↔ u ∈ cs.layerD 1 ∧ 0 < cs.treeBeta u := by rfl

/-- A `D_1`-subtree `T_u` (`u ∈ D_1`) is a null tree when `β(T_u) = 0`. -/
def IsNullTree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  u ∈ cs.layerD 1 ∧ cs.treeBeta u = 0

theorem isNullTree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsNullTree u = (u ∈ cs.layerD 1 ∧ cs.treeBeta u = 0) := by rfl

@[grind =]
theorem isNullTree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsNullTree u ↔ u ∈ cs.layerD 1 ∧ cs.treeBeta u = 0 := by rfl

theorem two_le_degree_of_isPositiveTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {u : V} (hu : cs.IsPositiveTree u) : 2 ≤ G.degree u := by
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu.1
  by_contra hlt2
  have hd1 : G.degree u = 1 := by have := cs.one_le_degree_of_mem_setD huD; omega
  have hb := cs.treeBeta_of_degree_eq_one huD hd1
  have hpos := alphaVal_pos (by omega : 3 ≤ ℓ)
  linarith [hu.2]

theorem isNullTree_iff_isFigOneTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : u ∈ cs.layerD 1) :
    cs.IsNullTree u ↔ cs.IsFigOneTree u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hu, cs.treeBeta_of_isFigOneTree h⟩⟩
  exact cs.isFigOneTree_of_treeBeta_eq_zero hℓ hG
    (mem_union_left _ (mem_union_left _ (mem_union_left _ hu))) h.2

/-- Family `𝒵_u` of null trees `T_x` connected to `T_u` by a gray edge. -/
noncomputable def connectedNullTrees (cs : CoreSetup ℓ G) (u : V) : Finset V := by
  classical exact (cs.layerD 1).filter fun x ↦
    cs.IsNullTree x ∧ ∃ a ∈ cs.subtreeVerts u, ∃ b ∈ cs.subtreeVerts x, s(a, b) ∈ cs.grayEdges

@[grind =]
theorem mem_connectedNullTrees (cs : CoreSetup ℓ G) {u x : V} :
    x ∈ cs.connectedNullTrees u ↔
      cs.IsNullTree x ∧ ∃ a ∈ cs.subtreeVerts u, ∃ b ∈ cs.subtreeVerts x,
        s(a, b) ∈ cs.grayEdges := by
  classical
  simp only [connectedNullTrees, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

theorem ne_of_mem_connectedNullTrees (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u x : V} (hu : u ∈ cs.layerD 1)
    (hx : x ∈ cs.connectedNullTrees u) : x ≠ u := by
  rintro rfl
  obtain ⟨hnull, a, ha, b, hb, hab⟩ := cs.mem_connectedNullTrees.mp hx
  have hfig := (cs.isNullTree_iff_isFigOneTree hℓ hG hu).mp hnull
  have hsg1 := cs.subtreeGray_of_isFigOneTree hfig
  have hne_ab : a ≠ b := (mem_edgeFinset.mp (cs.grayEdges_subset_edgeFinset hab)).ne
  have hga : 1 ≤ cs.grayDeg a := cs.pos_grayDeg_of_mem_grayEdges hab (Sym2.mem_mk_left a b)
  have hgb : 1 ≤ cs.grayDeg b := cs.pos_grayDeg_of_mem_grayEdges hab (Sym2.mem_mk_right a b)
  have hsum := Finset.add_le_sum (s := cs.subtreeVerts x) (f := cs.grayDeg)
    (fun _ _ ↦ Nat.zero_le _) ha hb hne_ab
  rw [← subtreeGray_def, hsg1] at hsum; omega

/-- Auxiliary initial charge `γ(T_u)` on positive trees and null trees. -/
noncomputable def gammaInit (cs : CoreSetup ℓ G) (u : V) : ℝ := by
  classical exact
    let x := cs.rootOf u
    if cs.IsPositiveTree u then
      if 0 < cs.grayDeg x then alphaVal ℓ / 3
      else if epsVal G x = 2 ∧ G.degree x = 3 then 2 * alphaVal ℓ
      else alphaVal ℓ
    else if cs.IsNullTree u then
      if 0 < cs.grayDeg x then alphaVal ℓ / 3 else alphaVal ℓ
    else 0

theorem gammaInit_eq_alpha_div_three_of_pos_grayDeg (cs : CoreSetup ℓ G) {u : V}
    (hu : cs.IsPositiveTree u ∨ cs.IsNullTree u) (hg : 0 < cs.grayDeg (cs.rootOf u)) :
    cs.gammaInit u = alphaVal ℓ / 3 := by
  classical
  unfold gammaInit; dsimp only
  rcases hu with hpos | hnull
  · simp only [hpos, ↓reduceIte, hg]
  · have hnpos : ¬cs.IsPositiveTree u := fun hp ↦ by linarith [hp.2, hnull.2]
    simp only [hnpos, ↓reduceIte, hnull, hg]

theorem gammaInit_eq_two_mul_alpha_of_zero_grayDeg (cs : CoreSetup ℓ G) {u : V}
    (hu : cs.IsPositiveTree u) (hg : cs.grayDeg (cs.rootOf u) = 0)
    (heps : epsVal G (cs.rootOf u) = 2) (hdeg : G.degree (cs.rootOf u) = 3) :
    cs.gammaInit u = 2 * alphaVal ℓ := by
  classical
  unfold gammaInit; dsimp only
  simp only [hu, ↓reduceIte, hg, lt_self_iff_false, heps, hdeg, and_self]

theorem gammaInit_eq_alpha_of_isPositiveTree (cs : CoreSetup ℓ G) {u : V}
    (hu : cs.IsPositiveTree u) (hg : cs.grayDeg (cs.rootOf u) = 0)
    (hnot : ¬(epsVal G (cs.rootOf u) = 2 ∧ G.degree (cs.rootOf u) = 3)) :
    cs.gammaInit u = alphaVal ℓ := by
  classical
  unfold gammaInit; dsimp only
  simp only [hu, ↓reduceIte, hg, lt_self_iff_false, hnot]

theorem gammaInit_eq_alpha_of_isNullTree (cs : CoreSetup ℓ G) {u : V}
    (hu : cs.IsNullTree u) (hg : cs.grayDeg (cs.rootOf u) = 0) :
    cs.gammaInit u = alphaVal ℓ := by
  classical
  unfold gammaInit; dsimp only
  have hnpos : ¬cs.IsPositiveTree u := fun hp ↦ by linarith [hp.2, hu.2]
  simp only [hnpos, ↓reduceIte, hu, hg, lt_self_iff_false]

theorem gammaInit_le_alpha_of_isNullTree (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) {u : V}
    (hu : cs.IsNullTree u) : cs.gammaInit u ≤ alphaVal ℓ := by
  classical
  have hpos := (alphaVal_pos hℓ).le
  have hnpos : ¬cs.IsPositiveTree u := fun hp ↦ by linarith [hp.2, hu.2]
  unfold gammaInit; dsimp only; simp only [hnpos, ↓reduceIte, hu]
  split_ifs <;> linarith

theorem gammaInit_nonneg (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) (u : V) :
    0 ≤ cs.gammaInit u := by
  classical
  have hpos := (alphaVal_pos hℓ).le
  unfold gammaInit; dsimp only; split_ifs <;> linarith

theorem gammaInit_le_two_mul_alpha (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) (u : V) :
    cs.gammaInit u ≤ 2 * alphaVal ℓ := by
  classical
  have hpos := (alphaVal_pos hℓ).le
  unfold gammaInit; dsimp only; split_ifs <;> linarith

theorem gammaInit_le_three_sub_epsVal (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : cs.IsPositiveTree u) :
    cs.gammaInit u ≤ (3 - (epsVal G u : ℝ)) * alphaVal ℓ := by
  classical
  have hpos := (alphaVal_pos (by omega : 3 ≤ ℓ)).le
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu.1
  have hu_ge2 := cs.two_le_degree_of_isPositiveTree hℓ hu
  have hV := cs.card_ge_three_of_mem_setD hℓ hG huD
  by_cases hpend : ∀ z : V, G.Adj u z → G.degree z ≠ 1
  · have heps1 := epsVal_eq_one_of_no_pendant hu_ge2 hpend
    rw [heps1, Nat.cast_one]
    linarith [cs.gammaInit_le_two_mul_alpha (by omega : 3 ≤ ℓ) u]
  · have heps2 := epsVal_eq_two_of_not_no_pendant hu_ge2 hpend
    obtain ⟨_, _, w, hwC, hw1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG huD heps2
    have hwu : G.Adj w u := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hwC).2.2
    have hxu := cs.adj_rootOf (by omega : 3 ≤ ℓ) hu.1
    have hxr := cs.rootOf_mem_roots (by omega : 3 ≤ ℓ) hu.1
    have hnot : ¬(epsVal G (cs.rootOf u) = 2 ∧ G.degree (cs.rootOf u) = 3) := by
      rintro ⟨heps_x, hdeg_x⟩
      have hx_ge2 := cs.two_le_degree_of_mem_roots hℓ hxr
      have hex_p : ∃ x' : V, G.Adj (cs.rootOf u) x' ∧ G.degree x' = 1 := by
        by_contra! hall; have := epsVal_eq_one_of_no_pendant hx_ge2 hall; omega
      obtain ⟨x', hxx', hx'1⟩ := hex_p
      have hwx' : w ≠ x' := by
        intro heq; subst x'
        have hrx := (adj_iff_of_degree_eq_one hw1 hwu (cs.rootOf u)).mp hxx'.symm
        have hdu1 := (cs.mem_layerD.mp hu.1).2.2.2
        have hdr0 := cs.distToRoots_eq_zero_of_mem_roots hxr
        rw [hrx] at hdr0; omega
      have hge4 := (degree_ge_of_degree_eq_one_pair (by omega : 5 ≤ 2 * ℓ) hV hG hwx'.symm
        hx'1 hw1 (neighborFinset_eq_singleton_of_degree_eq_one hx'1 hxx'.symm)
        (neighborFinset_eq_singleton_of_degree_eq_one hw1 hwu)).2 hxu.symm
      omega
    rw [heps2, Nat.cast_two]
    unfold gammaInit; dsimp only
    simp only [hu, ↓reduceIte, hnot]
    split_ifs <;> linarith

/-- Exceptional family `𝒢`: positive trees `T_u` of shape `IsFigTwoOne` (`Figure 2(i)`) with
`𝒵_u ≠ ∅`. -/
noncomputable def familyG (cs : CoreSetup ℓ G) : Finset V := by
  classical exact
    (cs.layerD 1).filter fun u ↦
      cs.IsPositiveTree u ∧ cs.IsFigTwoOne u ∧ (cs.connectedNullTrees u).Nonempty

@[grind =]
theorem mem_familyG (cs : CoreSetup ℓ G) {u : V} :
    u ∈ cs.familyG ↔
      cs.IsPositiveTree u ∧ cs.IsFigTwoOne u ∧ (cs.connectedNullTrees u).Nonempty := by
  classical
  simp only [familyG, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

/-- Exceptional family `ℱ` (`Figure 4`): positive trees `T_u` of shape `IsFigFourShape` with
`deg_G(r(T_u)) = 3`, `g(r(T_u)) = 0`, `ε(r(T_u)) = 2`, in which a `T_u`-pendant vertex is joined
to a null tree if and only if it lies in `D_{ℓ - 3}`. -/
noncomputable def familyF (cs : CoreSetup ℓ G) : Finset V := by
  classical exact
    (cs.layerD 1).filter fun u ↦
      cs.IsPositiveTree u ∧ cs.IsFigFourShape u ∧ G.degree (cs.rootOf u) = 3 ∧
        cs.grayDeg (cs.rootOf u) = 0 ∧ epsVal G (cs.rootOf u) = 2 ∧
        ∀ w ∈ cs.subtreeVerts u, cs.treeChildren w = ∅ →
          ((∃ o ∈ cs.connectedNullTrees u, ∃ b ∈ cs.subtreeVerts o, s(w, b) ∈ cs.grayEdges) ↔
            w ∈ cs.layerD (ℓ - 3))

@[grind =]
theorem mem_familyF (cs : CoreSetup ℓ G) {u : V} :
    u ∈ cs.familyF ↔
      cs.IsPositiveTree u ∧ cs.IsFigFourShape u ∧ G.degree (cs.rootOf u) = 3 ∧
        cs.grayDeg (cs.rootOf u) = 0 ∧ epsVal G (cs.rootOf u) = 2 ∧
        ∀ w ∈ cs.subtreeVerts u, cs.treeChildren w = ∅ →
          ((∃ o ∈ cs.connectedNullTrees u, ∃ b ∈ cs.subtreeVerts o, s(w, b) ∈ cs.grayEdges) ↔
            w ∈ cs.layerD (ℓ - 3)) := by
  classical
  simp only [familyF, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

/-- Exceptional family `𝒩`: null trees `T_u` satisfying `𝒵_u ≠ ∅`. -/
noncomputable def familyN (cs : CoreSetup ℓ G) : Finset V := by
  classical exact (cs.layerD 1).filter fun u ↦ cs.IsNullTree u ∧ (cs.connectedNullTrees u).Nonempty

@[grind =]
theorem mem_familyN (cs : CoreSetup ℓ G) {u : V} :
    u ∈ cs.familyN ↔ cs.IsNullTree u ∧ (cs.connectedNullTrees u).Nonempty := by
  classical
  simp only [familyN, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

/-! ### 3. Null-Tree Attachment Counting and Short-Walk Trapping Helpers -/

theorem card_connectedNullTrees_add_le_subtreeGray (cs : CoreSetup ℓ G)
    {u : V} {A : Finset V} (hA_sub : A ⊆ cs.subtreeVerts u)
    (hA_gray : ∀ x ∈ A, cs.grayDeg x = 1 ∧
      ¬∃ o ∈ cs.connectedNullTrees u, ∃ b ∈ cs.subtreeVerts o, s(x, b) ∈ cs.grayEdges) :
    (cs.connectedNullTrees u).card + A.card ≤ cs.subtreeGray u := by
  classical
  let GPairs : Finset (V × Sym2 V) :=
    (cs.subtreeVerts u).biUnion fun x ↦
      (cs.grayEdges.filter fun e ↦ x ∈ e).image fun e ↦ (x, e)
  have hGPairs_card : GPairs.card = cs.subtreeGray u := by
    rw [card_biUnion]
    · simp only [subtreeGray_def]; refine sum_congr rfl fun x _ ↦ ?_
      rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), grayDeg_apply]
    · intro x _ y _ hxy
      change Disjoint ((cs.grayEdges.filter fun e ↦ x ∈ e).image fun e ↦ (x, e))
        ((cs.grayEdges.filter fun e ↦ y ∈ e).image fun e ↦ (y, e))
      rw [Finset.disjoint_left]; rintro ⟨z, e⟩ hzx hzy
      simp only [mem_image] at hzx hzy
      obtain ⟨_, _, h1⟩ := hzx; obtain ⟨_, _, h2⟩ := hzy
      exact hxy ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  let pairOfNull : ∀ o : V, o ∈ cs.connectedNullTrees u → V × Sym2 V := fun o ho ↦
    let hex := (cs.mem_connectedNullTrees.mp ho).2
    (hex.choose, s(hex.choose, hex.choose_spec.2.choose))
  let pairOfA : V → V × Sym2 V := fun x ↦
    (x, if h : x ∈ A then
      ((Finset.card_pos (s := cs.grayEdges.filter fun e ↦ x ∈ e)).mp
        (by rw [← grayDeg_apply]; exact (hA_gray x h).1 ▸ Nat.one_pos)).choose
    else s(x, x))
  let NullPairs := (cs.connectedNullTrees u).attach.image fun o ↦ pairOfNull o.1 o.2
  let APairs := A.image pairOfA
  have hNull_sub : NullPairs ⊆ GPairs := by
    intro p hp; obtain ⟨⟨o, ho⟩, _, rfl⟩ := mem_image.mp hp
    have hex := (cs.mem_connectedNullTrees.mp ho).2
    refine mem_biUnion.mpr ⟨hex.choose, hex.choose_spec.1, mem_image.mpr
      ⟨s(hex.choose, hex.choose_spec.2.choose), mem_filter.mpr
        ⟨hex.choose_spec.2.choose_spec.2, Sym2.mem_mk_left _ _⟩, rfl⟩⟩
  have hA_pairs_sub : APairs ⊆ GPairs := by
    intro p hp; obtain ⟨x, hxA, rfl⟩ := mem_image.mp hp
    simp only [pairOfA, hxA, ↓reduceDIte]
    let hpos : (cs.grayEdges.filter fun e ↦ x ∈ e).Nonempty :=
      (Finset.card_pos (s := cs.grayEdges.filter fun e ↦ x ∈ e)).mp
        (by rw [← grayDeg_apply]; exact (hA_gray x hxA).1 ▸ Nat.one_pos)
    have hsp := mem_filter.mp hpos.choose_spec
    exact mem_biUnion.mpr ⟨x, hA_sub hxA,
      mem_image.mpr ⟨hpos.choose, mem_filter.mpr ⟨hsp.1, hsp.2⟩, rfl⟩⟩
  have hNull_inj : NullPairs.card = (cs.connectedNullTrees u).card := by
    rw [← card_attach (s := cs.connectedNullTrees u)]
    refine card_image_of_injOn fun ⟨o₁, ho₁⟩ _ ⟨o₂, ho₂⟩ _ heq ↦ ?_
    ext; dsimp only [pairOfNull] at heq
    have h1 := (cs.mem_connectedNullTrees.mp ho₁).2
    have h2 := (cs.mem_connectedNullTrees.mp ho₂).2
    let a₁ := h1.choose; let b₁ := h1.choose_spec.2.choose
    let a₂ := h2.choose; let b₂ := h2.choose_spec.2.choose
    have hb₁_sub : b₁ ∈ cs.subtreeVerts o₁ := h1.choose_spec.2.choose_spec.1
    have hb₂_sub : b₂ ∈ cs.subtreeVerts o₂ := h2.choose_spec.2.choose_spec.1
    have ha₂b₂ : s(a₂, b₂) ∈ cs.grayEdges := h2.choose_spec.2.choose_spec.2
    obtain ⟨ha_eq, he_eq⟩ := Prod.mk.inj heq
    change a₁ = a₂ at ha_eq; change s(a₁, b₁) = s(a₂, b₂) at he_eq
    have hb_eq : b₁ = b₂ := by
      rcases Sym2.eq_iff.mp he_eq with ⟨_, hb⟩ | ⟨hab, _⟩
      · exact hb
      · have hne : a₂ ≠ b₂ := (mem_edgeFinset.mp (cs.grayEdges_subset_edgeFinset ha₂b₂)).ne
        exact absurd (ha_eq.symm.trans hab) hne
    rw [hb_eq] at hb₁_sub
    exact cs.eq_of_mem_subtreeVerts_layerD_one (cs.mem_connectedNullTrees.mp ho₁).1.1
      (cs.mem_connectedNullTrees.mp ho₂).1.1 hb₁_sub hb₂_sub
  have hA_inj : APairs.card = A.card := card_image_of_injOn fun x₁ _ x₂ _ heq ↦
    congrArg Prod.fst heq
  have hdisj : Disjoint NullPairs APairs := by
    rw [Finset.disjoint_left]; intro p hpN hpA
    obtain ⟨⟨o, ho⟩, _, rfl⟩ := mem_image.mp hpN
    obtain ⟨x, hxA, hx_eq⟩ := mem_image.mp hpA
    have ha_eq : x = (cs.mem_connectedNullTrees.mp ho).2.choose := congrArg Prod.fst hx_eq
    have h1 := (cs.mem_connectedNullTrees.mp ho).2
    have hx_sub := h1.choose_spec.2.choose_spec.2
    have hxa : h1.choose = x := ha_eq.symm
    exact (hA_gray x hxA).2 ⟨o, ho, h1.choose_spec.2.choose, h1.choose_spec.2.choose_spec.1,
      hxa ▸ hx_sub⟩
  rw [← hNull_inj, ← hA_inj, ← card_union_of_disjoint hdisj, ← hGPairs_card]
  exact card_le_card (union_subset hNull_sub hA_pairs_sub)

theorem walk_length_ge_of_snd_isLeafGrayChain (cs : CoreSetup ℓ G) {c p y : V}
    {targetLvl : ℕ} (hc_chain : cs.IsLeafGrayChain c targetLvl)
    (hp_not : p ∉ cs.subtreeVerts c) (hy_not : y ∉ cs.subtreeVerts c)
    {W : G.Walk p y} (hW : W.IsPath) (hWnil : ¬W.Nil) (hsnd : W.snd = c) :
    targetLvl - cs.distToRoots c + 2 ≤ W.length := by
  obtain ⟨w, _, _, _, q, hq, hqlen, hqsup, hqdeg⟩ := cs.exists_walk_of_isLeafGrayChain hc_chain
  have hW_eq := (W.cons_tail_eq hWnil).symm
  have hW_pair := (Walk.cons_isPath_iff (W.adj_snd hWnil) W.tail).mp (hW_eq ▸ hW)
  let W₁ : G.Walk c y := W.tail.copy hsnd rfl
  have hW₁ : W₁.IsPath := (Walk.isPath_copy _ _ _).mpr hW_pair.1
  have hp_not_W₁ : p ∉ W₁.support := by simpa [W₁] using hW_pair.2
  have hp_not_q : p ∉ q.support := fun hm ↦ hp_not (hqsup ▸ List.mem_toFinset.mpr hm)
  have hy_not_q : y ∉ q.support := fun hm ↦ hy_not (hqsup ▸ List.mem_toFinset.mpr hm)
  obtain ⟨R', hR'⟩ := deg_two_chain_forced q hq hp_not_q (hsnd ▸ W.adj_snd hWnil)
    (fun z hz _ ↦ hqdeg z hz) W₁ hW₁ hp_not_W₁ (fun z hz _ heq ↦ hy_not_q (heq ▸ hz))
  have hR'pos : 1 ≤ R'.length := by
    by_contra hlt; have h0 : R'.length = 0 := by omega
    exact hy_not_q ((Walk.length_eq_zero_iff.mp h0).eq ▸ q.end_mem_support)
  have hWlen := W.length_tail_add_one hWnil
  have hW₁len : W₁.length = W.tail.length := Walk.length_copy _ _ _
  have hR'len := congrArg Walk.length hR'
  rw [Walk.length_append, hqlen] at hR'len
  omega

theorem walk_penultimate_eq_rootOf_of_isFigOneTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {o y : V} (ho1 : o ∈ cs.layerD 1) (ho_fig : cs.IsFigOneTree o)
    (hy_not : y ∉ cs.subtreeVerts o) {Q : G.Walk y o} (hQ : Q.IsPath) (hQnil : ¬Q.Nil)
    (hQlen : Q.length < ℓ - 3) : Q.penultimate = cs.rootOf o := by
  obtain ⟨w, _, hwo, _, q, hq, hqlen, hqsup, hqdeg⟩ :=
    cs.exists_walk_of_isLeafGrayChain (cs.isFigOneTree_iff.mp ho_fig)
  have hdo : cs.distToRoots o = 1 := (cs.mem_layerD.mp ho1).2.2.2
  rw [hdo] at hqlen
  have hqnil : ¬q.Nil := fun h ↦ hwo h.eq.symm
  have hsnd_mem : q.snd ∈ cs.subtreeVerts o :=
    hqsup ▸ List.mem_toFinset.mpr (q.getVert_mem_support 1)
  have hro_not : cs.rootOf o ∉ cs.subtreeVerts o := fun hm ↦ by
    have hrM := cs.rootOf_mem_roots (by omega) ho1
    have := (cs.mem_subtreeVerts.mp hm).2.1
    rcases cs.mem_roots.mp hrM with hB | hD0
    · exact (cs.mem_remD.mp (cs.setD_subset_remD this)).2.2.1 hB
    · exact (cs.mem_remD.mp (cs.setD_subset_remD this)).2.2.2 hD0
  have hne : cs.rootOf o ≠ q.snd := fun h ↦ hro_not (h ▸ hsnd_mem)
  have ho_iff := adj_iff_of_degree_eq_two (hqdeg o q.start_mem_support)
    (cs.adj_rootOf (by omega) ho1) (q.adj_snd hqnil) hne
  rcases (ho_iff Q.penultimate).mp (Q.adj_penultimate hQnil).symm with hroot | hqsnd
  · exact hroot
  · exfalso
    have hQrev_nil : ¬Q.reverse.Nil := by simpa using hQnil
    have hQrev_snd : Q.reverse.snd = q.snd := by simpa using hqsnd
    have hy_not_q : y ∉ q.support := fun hm ↦ hy_not (hqsup ▸ List.mem_toFinset.mpr hm)
    obtain ⟨R', hR'⟩ := deg_two_path_first_step_forced q hq hqnil (fun z hz _ ↦ hqdeg z hz)
      Q.reverse hQ.reverse hQrev_nil hQrev_snd (fun z hz _ heq ↦ hy_not_q (heq ▸ hz))
    have hlen := congrArg Walk.length hR'
    rw [Walk.length_reverse, Walk.length_append, hqlen] at hlen
    omega

theorem walk_snd_eq_parent_of_children_chains (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {x p o : V} (hxD : x ∈ cs.setD) (hdx : cs.distToRoots x ≤ 3) (hbp : cs.blackParent x = some p)
    (hgx0 : cs.grayDeg x = 0) (ho_not : ∀ c ∈ cs.treeChildren x, o ∉ cs.subtreeVerts c)
    {W : G.Walk x o} (hW : W.IsPath) (hWnil : ¬W.Nil) (hWlen : W.length ≤ ℓ - 7)
    (hch : ∀ c ∈ cs.treeChildren x, W.snd = c → ∃ t ≥ ℓ - 4, cs.IsLeafGrayChain c t) :
    W.snd = p := by
  have hadj := (cs.adj_iff_of_grayDeg_eq_zero hxD hbp hgx0 W.snd).mp (W.adj_snd hWnil)
  rcases hadj with hp | hcC
  · exact hp
  · exfalso
    obtain ⟨t, ht, hchain⟩ := hch W.snd hcC rfl
    have hdc : cs.distToRoots W.snd = cs.distToRoots x + 1 := cs.distToRoots_of_mem_treeChildren hcC
    have hlen := cs.walk_length_ge_of_snd_isLeafGrayChain hchain
      (fun hm ↦ by have := cs.distToRoots_le_of_mem_subtreeVerts hm; omega)
      (ho_not W.snd hcC) hW hWnil rfl
    omega

theorem adj_rootOf_of_length_three_walk (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u o : V}
    (hu1 : u ∈ cs.layerD 1) (ho : cs.IsNullTree o) (hou : o ≠ u)
    {Q : G.Walk u o} (hQ : Q.IsPath) (hQlen : Q.length = 3) (hQsnd : Q.snd = cs.rootOf u) :
    G.Adj (cs.rootOf u) (cs.rootOf o) := by
  have ho_fig := (cs.isNullTree_iff_isFigOneTree hℓ hG ho.1).mp ho
  have hQnil : ¬Q.Nil := fun h ↦ hou h.eq.symm
  have hu_not_o : u ∉ cs.subtreeVerts o := fun hm ↦
    Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu1 ho.1 hou.symm)
      (cs.self_mem_subtreeVerts (cs.mem_setD_of_mem_layerD_one (by omega) hu1)) hm
  have hpen := cs.walk_penultimate_eq_rootOf_of_isFigOneTree hℓ ho.1 ho_fig hu_not_o hQ hQnil
    (by omega)
  have hadj := Q.adj_getVert_succ (by omega : 1 < Q.length)
  have hv1 : Q.getVert 1 = cs.rootOf u := hQsnd
  have hv2 : Q.getVert 2 = cs.rootOf o := by
    have heq : (2 : ℕ) = Q.length - 1 := by omega
    rw [heq]; exact hpen
  rwa [hv1, hv2] at hadj

theorem leafGrayChain_branch_root_adj (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u w c c' o : V}
    (hu1 : u ∈ cs.layerD 1) (ho : cs.IsNullTree o) (hou : o ≠ u)
    (hdisj_cc' : Disjoint (cs.subtreeVerts c) (cs.subtreeVerts c'))
    (hc_sub : cs.subtreeVerts c ⊆ cs.subtreeVerts u)
    (hc'_sub : cs.subtreeVerts c' ⊆ cs.subtreeVerts u)
    (hwc : G.Adj w c) (hwc' : G.Adj w c') {tc tc' : ℕ} (htc : tc = ℓ - 2)
    (hsum_len : 2 * ℓ - 1 ≤ (2 * ℓ - 5 - cs.distToRoots w) + (tc' - cs.distToRoots c'))
    (hc_chain : cs.IsLeafGrayChain c tc) (hc'_chain : cs.IsLeafGrayChain c' tc')
    (hdw : cs.distToRoots w ≤ 3) (hdc : cs.distToRoots c = cs.distToRoots w + 1)
    {a b : V} (ha : a ∈ cs.subtreeVerts c) (hb : b ∈ cs.subtreeVerts o)
    (hab : s(a, b) ∈ cs.grayEdges)
    (hstep : ∀ (R : G.Walk w o), R.IsPath → R.length = cs.distToRoots w + 2 → c ∉ R.support →
      ∃ Q : G.Walk u o, Q.IsPath ∧ Q.length = 3 ∧ Q.snd = cs.rootOf u) :
    s(cs.rootOf u, cs.rootOf o) ∈ cs.grayEdges := by
  obtain ⟨_, wa, hwaL, _, hch_a, hga, hrest_a⟩ := cs.isLeafGrayChain_iff.mp hc_chain
  have hwa_eq_a : wa = a := by
    by_contra hne
    have := hrest_a a ha fun h' ↦ hne h'.symm
    have := cs.pos_grayDeg_of_mem_grayEdges hab (Sym2.mem_mk_left a b); omega
  subst wa
  obtain ⟨p₁, hp₁, hp₁len, hp₁sup⟩ := cs.exists_walk_of_isBlackChain hch_a
  have hp₁deg := cs.degree_eq_two_of_isBlackChain_grayDeg hch_a hga hrest_a
  have ho_fig := (cs.isNullTree_iff_isFigOneTree hℓ hG ho.1).mp ho
  obtain ⟨_, wb, hwbL, _, hch_b, hgb, hrest_b⟩ :=
    cs.isLeafGrayChain_iff.mp (cs.isFigOneTree_iff.mp ho_fig)
  have hwb_eq_b : wb = b := by
    by_contra hne
    have := hrest_b b hb fun h' ↦ hne h'.symm
    have := cs.pos_grayDeg_of_mem_grayEdges hab (Sym2.mem_mk_right a b); omega
  subst wb
  obtain ⟨p₂, hp₂, hp₂len, hp₂sup⟩ := cs.exists_walk_of_isBlackChain hch_b
  have hp₂deg := cs.degree_eq_two_of_isBlackChain_grayDeg hch_b hgb hrest_b
  obtain ⟨wc', _, _, _, q', hq', hq'len, hq'sup, hq'deg⟩ :=
    cs.exists_walk_of_isLeafGrayChain hc'_chain
  have hab_adj : G.Adj a b := mem_edgeFinset.mp (cs.grayEdges_subset_edgeFinset hab)
  have hdisj_uo := cs.subtreeVerts_disjoint_of_layerD_one hu1 ho.1 hou.symm
  have hp₁_p₂_disj : List.Disjoint p₁.support p₂.support.reverse := fun z hz₁ hz₂ ↦
    Finset.disjoint_left.mp hdisj_uo (hc_sub (hp₁sup ▸ List.mem_toFinset.mpr hz₁))
      (hp₂sup ▸ List.mem_toFinset.mpr (by simpa using hz₂))
  let P_long : G.Walk c o := p₁.append (Walk.cons hab_adj p₂.reverse)
  have hP_long : P_long.IsPath := by
    refine (Walk.isPath_append p₁ (Walk.cons hab_adj p₂.reverse)).mpr ⟨hp₁, ?_, ?_⟩
    · simpa using hp₂.reverse
    · intro z hz₁ hz₂
      rw [Walk.support_cons, List.tail_cons, Walk.support_reverse] at hz₂
      exact hp₁_p₂_disj hz₁ (by simpa using hz₂)
  have hP_deg : ∀ z ∈ P_long.support, G.degree z = 2 := fun z hz ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with h1 | rfl | h2
    · exact hp₁deg z (hp₁sup ▸ List.mem_toFinset.mpr h1)
    · exact hp₁deg _ (hp₁sup ▸ List.mem_toFinset.mpr p₁.end_mem_support)
    · exact hp₂deg z (hp₂sup ▸ List.mem_toFinset.mpr h2)
  have hdisj_P_q' : List.Disjoint P_long.support q'.support := fun z hzP hzq' ↦ by
    have hzc' : z ∈ cs.subtreeVerts c' := hq'sup ▸ List.mem_toFinset.mpr hzq'
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_reverse,
      List.mem_reverse] at hzP
    rcases hzP with h1 | rfl | h2
    · exact Finset.disjoint_left.mp hdisj_cc' (hp₁sup ▸ List.mem_toFinset.mpr h1) hzc'
    · exact Finset.disjoint_left.mp hdisj_cc'
        (hp₁sup ▸ List.mem_toFinset.mpr p₁.end_mem_support) hzc'
    · exact Finset.disjoint_left.mp hdisj_uo (hc'_sub hzc') (hp₂sup ▸ List.mem_toFinset.mpr h2)
  have hdo : cs.distToRoots o = 1 := (cs.mem_layerD.mp ho.1).2.2.2
  have hda : cs.distToRoots a = tc := (cs.mem_layerD.mp hwaL).2.2.2
  have hdb : cs.distToRoots b = ℓ - 2 := (cs.mem_layerD.mp hwbL).2.2.2
  have hP_len : P_long.length = 2 * ℓ - 5 - cs.distToRoots w := by
    simp only [P_long, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp₁len, hp₂len,
      hda, hdb, hdo, htc]
    omega
  obtain ⟨_, R, hR, hRlen, hc_not⟩ :=
    exists_path_of_disjoint_deg_two_paths (by omega : 5 ≤ 2 * ℓ) hG
      P_long hP_long rfl hP_deg q' hq' rfl hq'deg hdisj_P_q' (by omega) hwc.symm hwc'.symm
  obtain ⟨Q, hQ, hQlen, hQsnd⟩ := hstep R hR (by omega) hc_not
  exact cs.grayEdge_of_mem_roots (cs.rootOf_mem_roots (by omega) hu1)
    (cs.rootOf_mem_roots (by omega) ho.1)
    (cs.adj_rootOf_of_length_three_walk hℓ hG hu1 ho hou hQ hQlen hQsnd)

end CoreSetup

end Papers.arxiv_2506_09767
