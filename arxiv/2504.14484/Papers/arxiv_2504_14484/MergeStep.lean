module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. A. Buslov (Vasily Buslov), "Digraphs of potential barriers: properties of their tree
structure and algorithm for constructing minimum spanning forests", arXiv:2504.14484
(2025-04-20), https://arxiv.org/abs/2504.14484. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import «Papers».arxiv_2504_14484.BarrierReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single Tree-Merging Step for Barrier Digraph Forests

This module formalizes the tree-reorienting merge step of Section 7.5 of V. A. Buslov, *Digraphs
of potential barriers: properties of their tree structure and algorithm for constructing minimum
spanning forests* (`arXiv:2504.14484`, snapshot dated 2025-04-20), under standard Lean axioms:

1. **Single merge step (`mergeTreeStep`)**:
   given an entering forest `F`, root `y`, vertex `a ∈ F.enteringTreeFinset y`, and target `b`,
   reorient the tree `T^F_y` toward root `a` and adjoin the exiting arc `(a, b)`.
2. **Structural descendant & forest membership properties**:
   preservation of arcs outside `F.enteringTreeFinset y` (`mergeTreeStep_adj_of_notMem`),
   descendant membership `mergeTreeStep_isDescendant`, and membership in `(k - 1)`-tree entering
   forests (`mergeTreeStep_mem_enteringForestsK_pred`).
3. **Barrier weight update and optimality**:
   component weight identity `arcWeightOn_mergeTreeStep`, global weight update
   `arcWeight_mergeTreeStep`, optimality `mergeTreeStep_mem_minEnteringForestsK`, and the
   merged-tree $\lambda^\bullet$ formula `enlarged_lambdaBullet_mergeTreeStep`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `mergeTreeStep`, `mergeTreeStep_def`, `mergeTreeStep_of_mem`, `mergeTreeStep_of_notMem`,
  `mergeTreeStep_adj_exit`, `mergeTreeStep_adj_of_notMem`
- `mergeTreeStep_isDescendant`, `mergeTreeStep_mem_enteringForestsK_pred`
- `arcWeightOn_mergeTreeStep`, `arcWeight_mergeTreeStep`
- `mergeTreeStep_mem_minEnteringForestsK`, `enlarged_lambdaBullet_mergeTreeStep`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Section 7.5 (`lines 1011–1021`, Eq. `uaby`): `mergeTreeStep`, `mergeTreeStep_isDescendant`,
    `arcWeightOn_mergeTreeStep`, `arcWeight_mergeTreeStep`,
    `mergeTreeStep_mem_minEnteringForestsK`, `enlarged_lambdaBullet_mergeTreeStep`.

-/

public section

open Finset Function Relation Digraph SimpleGraph

namespace Papers.arxiv_2504_14484

section MergeStep
variable {V : Type*} [Fintype V]

/-- Single merge step: given an entering forest `F` with root `y`, vertex
`a ∈ F.enteringTreeFinset y`, and target `b`, reorient `T^F_y` toward root `a` and add the
exiting arc `(a, b)` (leaving `F` unchanged if `a ∉ F.enteringTreeFinset y`). -/
noncomputable def mergeTreeStep (F : Digraph V) (y a b : V) : Digraph V :=
  @dite (Digraph V) (a ∈ F.enteringTreeFinset y) (Classical.propDecidable _)
    (fun ha ↦
      let Sy := F.enteringTreeFinset y
      let U := (F.restrictVerts (Sy : Set V)).toSimpleGraphInclusive
      let Ta := SimpleGraph.orientToRootOn U (Sy : Set V) ha
      let Tex : Digraph V := ⟨fun u w ↦ Ta.Adj u w ∨ (u = a ∧ w = b)⟩
      F.replaceOutArcs Tex (Sy : Set V))
    (fun _ ↦ F)

theorem mergeTreeStep_def (F : Digraph V) (y a b : V) :
    mergeTreeStep F y a b =
      @dite (Digraph V) (a ∈ F.enteringTreeFinset y) (Classical.propDecidable _)
        (fun ha ↦
          let Sy := F.enteringTreeFinset y
          let U := (F.restrictVerts (Sy : Set V)).toSimpleGraphInclusive
          let Ta := SimpleGraph.orientToRootOn U (Sy : Set V) ha
          let Tex : Digraph V := ⟨fun u w ↦ Ta.Adj u w ∨ (u = a ∧ w = b)⟩
          F.replaceOutArcs Tex (Sy : Set V))
        (fun _ ↦ F) := by rfl

theorem mergeTreeStep_of_mem {F : Digraph V} {y a b : V} (ha : a ∈ F.enteringTreeFinset y) :
    mergeTreeStep F y a b =
      F.replaceOutArcs
        ⟨fun u w ↦ (SimpleGraph.orientToRootOn
            ((F.restrictVerts (F.enteringTreeFinset y : Set V)).toSimpleGraphInclusive)
            (F.enteringTreeFinset y : Set V) ha).Adj u w ∨ (u = a ∧ w = b)⟩
        (F.enteringTreeFinset y : Set V) := by
  rw [mergeTreeStep_def]
  split_ifs
  rfl

theorem mergeTreeStep_of_notMem {F : Digraph V} {y a b : V} (ha : a ∉ F.enteringTreeFinset y) :
    mergeTreeStep F y a b = F := by
  rw [mergeTreeStep_def]
  split_ifs
  rfl

/-- When `a ∈ F.enteringTreeFinset y`, the exiting arc `(a, b)` is present in
`mergeTreeStep F y a b`. -/
theorem mergeTreeStep_adj_exit {F : Digraph V} {y a b : V} (ha : a ∈ F.enteringTreeFinset y) :
    (mergeTreeStep F y a b).Adj a b := by
  rw [mergeTreeStep_of_mem ha, replaceOutArcs_adj]
  exact Or.inl ⟨Finset.mem_coe.mpr ha, Or.inr ⟨rfl, rfl⟩⟩

private lemma mergeTreeStep_components_setup {G : SimpleGraph V} {F : Digraph V}
    (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest) {y a b : V}
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b) :
    let Sy := F.enteringTreeFinset y
    let U := (F.restrictVerts (Sy : Set V)).toSimpleGraphInclusive
    let Ta := SimpleGraph.orientToRootOn U (Sy : Set V) ha
    let Tex : Digraph V := ⟨fun u w ↦ Ta.Adj u w ∨ (u = a ∧ w = b)⟩
    G.IsUndirTreeOn (Sy : Set V) U ∧
      G.toDigraph.IsEnteringTreeOn (Sy : Set V) a Ta ∧
      IsExitingTreeOn G.toDigraph Sy a Tex ∧
      Tex.SupportedOn (insert b (Sy : Set V)) ∧
      (∀ w, ¬ Tex.Adj b w) := by
  intro Sy U Ta Tex
  have hy_sink : F.IsSink y := mem_enteringRootFinset_iff.mp hy
  have hy_mem : y ∈ (Sy : Set V) := Finset.mem_coe.mpr (mem_enteringTreeFinset_iff.mpr .refl)
  have hTy_base := hF.isEnteringTreeOn_enteringTreeVerts hy_sink
  rw [← coe_enteringTreeFinset F y] at hTy_base
  have hTy : G.toDigraph.IsEnteringTreeOn (Sy : Set V) y (F.restrictVerts (Sy : Set V)) :=
    ⟨le_trans (F.restrictVerts_le _) hFD, hTy_base.2.1, hTy_base.2.2.1, hTy_base.2.2.2.1,
      hTy_base.2.2.2.2.1, hTy_base.2.2.2.2.2⟩
  have hU : G.IsUndirTreeOn (Sy : Set V) U :=
    ((SimpleGraph.enteringTreeOnEquivUndirTreeOn G (Sy : Set V) hy_mem) ⟨_, hTy⟩).2
  have hTa : G.toDigraph.IsEnteringTreeOn (Sy : Set V) a Ta :=
    SimpleGraph.isEnteringTreeOn_orientToRootOn hU ha
  have hTex_res : Tex.restrictVerts (Sy : Set V) = Ta := by
    ext u w
    simp only [Digraph.restrictVerts_adj, Finset.mem_coe, Tex]
    constructor
    · rintro ⟨(h | ⟨_, rfl⟩), _, hw⟩
      · exact h
      · exact (hb hw).elim
    · intro h
      exact ⟨Or.inl h, hTa.supportedOn h⟩
  have hTex : IsExitingTreeOn G.toDigraph Sy a Tex := by
    rw [isExitingTreeOn_iff_exists_restrictVerts]
    refine ⟨ha, b, hb, hab, hTex_res ▸ hTa, fun u w ↦ ?_⟩
    rw [hTex_res]
  have hTex_supp : Tex.SupportedOn (insert b (Sy : Set V)) := fun u w huw ↦ by
    rcases huw with h | ⟨rfl, rfl⟩
    · exact ⟨.inr (hTa.supportedOn h).1, .inr (hTa.supportedOn h).2⟩
    · exact ⟨.inr (Finset.mem_coe.mpr ha), .inl rfl⟩
  have hb_sink : ∀ w, ¬ Tex.Adj b w := fun w hbw ↦ by
    rcases hbw with h | ⟨hba, _⟩
    · exact hb (Finset.mem_coe.mp (hTa.supportedOn h).1)
    · exact hb (hba ▸ ha)
  exact ⟨hU, hTa, hTex, hTex_supp, hb_sink⟩

/-- Adjacency outside `F.enteringTreeFinset y` is unchanged by `mergeTreeStep`. -/
theorem mergeTreeStep_adj_of_notMem {F : Digraph V} {y a b u w : V}
    (hu : u ∉ F.enteringTreeFinset y) :
    (mergeTreeStep F y a b).Adj u w ↔ F.Adj u w := by
  by_cases ha : a ∈ F.enteringTreeFinset y
  · rw [mergeTreeStep_of_mem ha, replaceOutArcs_adj]
    have hu_coe : u ∉ (F.enteringTreeFinset y : Set V) := Finset.mem_coe.not.mpr hu
    exact ⟨fun h ↦ h.elim (fun h1 ↦ (hu_coe h1.1).elim) (·.2), fun h ↦ Or.inr ⟨hu_coe, h⟩⟩
  · rw [mergeTreeStep_of_notMem ha]

/-- **Merge step produces a descendant**: reorienting `T^F_y` toward `a ∈ F.enteringTreeFinset y`
and adding `(a, b)` with `b ∉ F.enteringTreeFinset y` produces a descendant
`mergeTreeStep F y a b` of `F` at `y`. -/
theorem mergeTreeStep_isDescendant {G : SimpleGraph V} {F : Digraph V}
    (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest) {y a b : V}
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b) :
    IsDescendant G.toDigraph F (mergeTreeStep F y a b) y := by
  classical
  let Sy := F.enteringTreeFinset y
  let U := (F.restrictVerts (Sy : Set V)).toSimpleGraphInclusive
  let Ta := SimpleGraph.orientToRootOn U (Sy : Set V) ha
  let Tex : Digraph V := ⟨fun u w ↦ Ta.Adj u w ∨ (u = a ∧ w = b)⟩
  obtain ⟨_, hTa, hTex, _, _⟩ := mergeTreeStep_components_setup hFD hF hy ha hb hab
  obtain ⟨r, hrSy, hTr, _⟩ := hTex
  have hMr_eq : mergeTreeStep F y a b = F.replaceOutArcs Tex (Sy : Set V) :=
    mergeTreeStep_of_mem ha
  let F' := mergeTreeStep F y a b
  have hy_sink : F.IsSink y := mem_enteringRootFinset_iff.mp hy
  have hin : F.inCutSet (Sy : Set V) = ∅ := by
    dsimp only [Sy]; rw [coe_enteringTreeFinset]; exact F.inCutSet_enteringTreeVerts_eq_empty y
  have hF'_mem := replaceOutArcs_mem_of_inCutSet hFD hF hTr.le hTr.isEnteringForest hin
  rw [← hMr_eq] at hF'_mem
  have hF'_roots : F'.enteringRootFinset = F.enteringRootFinset.erase y := by
    ext x
    simp only [F', hMr_eq, mem_enteringRootFinset_iff, isSink_replaceOutArcs_iff, Finset.mem_coe,
      Finset.mem_erase]
    constructor
    · rintro (⟨hxS, hxT⟩ | ⟨hxS, hxF⟩)
      · have hxr : ReflTransGen _ x r := hTr.reaches (Or.inr (Finset.mem_coe.mpr hxS))
        have heq : x = r := (hxT.eq_of_reflTransGen hxr).symm
        exact (hrSy (heq ▸ hxS)).elim
      · exact ⟨fun h ↦ hxS (h ▸ mem_enteringTreeFinset_iff.mpr .refl), hxF⟩
    · rintro ⟨hxy, hxF⟩
      refine Or.inr ⟨fun hm ↦ hxy (hF.eq_root_of_mem_enteringTreeVerts hxF hy_sink
        (self_mem_enteringTreeVerts F x) (mem_enteringTreeVerts_iff.mpr
        (mem_enteringTreeFinset_iff.mp hm))), hxF⟩
  have hF'_pseudo : IsPseudoDescendant G.toDigraph F F' y := by
    refine ⟨hFD, hF, hF'_mem.1, hF'_mem.2, hy_sink, ?_, fun q hq ↦ ?_⟩
    · ext x
      have hx' : x ∈ F'.enteringRootFinset ↔ x ∈ F.enteringRootFinset.erase y := by
        rw [hF'_roots]
      simpa [mem_enteringRootFinset_iff, mem_enteringRoots_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, and_comm] using hx'
    · ext u w
      simp only [Digraph.restrictVerts_adj]
      have hq_mem : q ∈ F.enteringRootFinset.erase y :=
        hF'_roots ▸ mem_enteringRootFinset_iff.mpr hq
      have hqne : q ≠ y := (Finset.mem_erase.mp hq_mem).1
      have hqF : F.IsSink q := mem_enteringRootFinset_iff.mp (Finset.mem_erase.mp hq_mem).2
      have hdj : Disjoint (F.enteringTreeVerts q) (Sy : Set V) := by
        dsimp only [Sy]; rw [coe_enteringTreeFinset]
        exact hF.disjoint_enteringTreeVerts hqF hy_sink hqne
      constructor
      · rintro ⟨huw, huq, hwq⟩
        have huS : u ∉ Sy := by simpa [Sy] using Set.disjoint_left.mp hdj huq
        exact ⟨(mergeTreeStep_adj_of_notMem huS).mp huw, huq, hwq⟩
      · rintro ⟨huw, huq, hwq⟩
        have huS : u ∉ Sy := by simpa [Sy] using Set.disjoint_left.mp hdj huq
        exact ⟨(mergeTreeStep_adj_of_notMem huS).mpr huw, huq, hwq⟩
  have hF'_tree : (F'.induce (F.enteringTreeVerts y)).IsEnteringTree := by
    have ha_mem : a ∈ F.enteringTreeVerts y := mem_enteringTreeVerts_iff.mpr
      (mem_enteringTreeFinset_iff.mp ha)
    have h_ind_at : (F'.induce (F.enteringTreeVerts y)).IsEnteringTreeAt ⟨a, ha_mem⟩ := by
      refine ⟨hF'_mem.2.induce _, fun ⟨w, hw⟩ haw ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hFw : F'.Adj a w := Digraph.induce_adj.mp haw
        have hawT : Tex.Adj a w := by
          have ha_coe : a ∈ (Sy : Set V) := Finset.mem_coe.mpr ha
          have h1 : (F.replaceOutArcs Tex (Sy : Set V)).Adj a w := by rwa [← hMr_eq]
          exact ((replaceOutArcs_adj F Tex (Sy : Set V) a w).mp h1).elim (·.2)
            (fun h ↦ (h.1 ha_coe).elim)
        rcases hawT with hTa_adj | ⟨_, rfl⟩
        · exact hTa.isSink w hTa_adj
        · exact hb (mem_enteringTreeFinset_iff.mpr (mem_enteringTreeVerts_iff.mp hw))
      · have hxS : x ∈ (Sy : Set V) := by
          dsimp only [Sy]; rw [coe_enteringTreeFinset]; exact hx
        have hreach := hTa.reaches hxS
        have hlift : ∀ {c d : V}, ReflTransGen Ta.Adj c d →
            (hc : c ∈ F.enteringTreeVerts y) → (hd : d ∈ F.enteringTreeVerts y) →
            ReflTransGen (F'.induce (F.enteringTreeVerts y)).Adj ⟨c, hc⟩ ⟨d, hd⟩ := by
          intro c d hcd
          induction hcd with
          | refl => intro hc hd; cases Subsingleton.elim hc hd; exact .refl
          | @tail e f _ hef ih =>
            intro hc hf
            have heS : e ∈ (Sy : Set V) := (hTa.supportedOn hef).1
            have he : e ∈ F.enteringTreeVerts y := by
              dsimp only [Sy] at heS; rwa [← coe_enteringTreeFinset F y]
            have heF' : F'.Adj e f := by
              change (mergeTreeStep F y a b).Adj e f
              rw [hMr_eq, replaceOutArcs_adj]
              exact Or.inl ⟨heS, Or.inl hef⟩
            exact (ih hc he).tail (Digraph.induce_adj.mpr heF')
        exact hlift hreach hx ha_mem
    exact h_ind_at.isEnteringTree
  exact ⟨hF'_pseudo, hF'_tree⟩

/-- Merging one tree of a `k`-tree entering forest produces a `(k - 1)`-tree entering forest. -/
theorem mergeTreeStep_mem_enteringForestsK_pred {G : SimpleGraph V} {F : Digraph V} {k : ℕ}
    (hFk : F ∈ enteringForestsK G.toDigraph k) {y a b : V}
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b) :
    mergeTreeStep F y a b ∈ enteringForestsK G.toDigraph (k - 1) := by
  have hF' := mem_enteringForestsK_iff.mp hFk
  exact (mergeTreeStep_isDescendant hF'.1 hF'.2.1 hy ha hb hab).1.mem_enteringForestsK hFk

/-- **Barrier weight of a merged tree**: for any entering forest `F ≤ G.toDigraph` and symmetric
potential `p`, the barrier weight of `mergeTreeStep F y a b` on `F.enteringTreeFinset y` equals
`arcWeightOn (barrierWeight p) F (F.enteringTreeFinset y) + p a b - p y y`. -/
theorem arcWeightOn_mergeTreeStep {G : SimpleGraph V} {F : Digraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    {y a b : V} (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b) :
    arcWeightOn (barrierWeight p) (mergeTreeStep F y a b) (F.enteringTreeFinset y) =
      arcWeightOn (barrierWeight p) F (F.enteringTreeFinset y) + p a b - p y y := by
  classical
  let Sy := F.enteringTreeFinset y
  obtain ⟨hU, hTa, hTex, hTex_supp, hb_sink⟩ :=
    mergeTreeStep_components_setup hFD hF hy ha hb hab
  let U := (F.restrictVerts (Sy : Set V)).toSimpleGraphInclusive
  let Ta := SimpleGraph.orientToRootOn U (Sy : Set V) ha
  let Tex : Digraph V := ⟨fun u w ↦ Ta.Adj u w ∨ (u = a ∧ w = b)⟩
  have hMr_eq : mergeTreeStep F y a b = F.replaceOutArcs Tex (Sy : Set V) :=
    mergeTreeStep_of_mem ha
  have hy_sink : F.IsSink y := mem_enteringRootFinset_iff.mp hy
  have hyS : y ∈ Sy := mem_enteringTreeFinset_iff.mpr .refl
  have hTy_base := hF.isEnteringTreeOn_enteringTreeVerts hy_sink
  rw [← coe_enteringTreeFinset F y] at hTy_base
  have hTy : G.toDigraph.IsEnteringTreeOn (Sy : Set V) y (F.restrictVerts (Sy : Set V)) :=
    ⟨le_trans (F.restrictVerts_le _) hFD, hTy_base.2.1, hTy_base.2.2.1, hTy_base.2.2.2.1,
      hTy_base.2.2.2.2.1, hTy_base.2.2.2.2.2⟩
  have hF_w : arcWeightOn (barrierWeight p) F Sy =
      arcWeight (barrierWeight p) (F.restrictVerts (Sy : Set V)) :=
    arcWeightOn_eq_arcWeight_restrictVerts (barrierWeight p) F Sy (by
      dsimp only [Sy]; rw [coe_enteringTreeFinset]
      exact hF.outCutSet_enteringTreeVerts_eq_empty hy_sink)
  have hTex_compl : arcWeightOn (barrierWeight p) Tex (Finset.univ \ Sy) = 0 := by
    simp only [arcWeightOn_def]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hiS : i ∉ Sy := (Finset.mem_sdiff.mp hi).2
    refine ite_eq_right fun hij : Tex.Adj i j ↦ ?_
    rcases Set.mem_insert_iff.mp (hTex_supp hij).1 with rfl | hi_in
    · exact (hb_sink j hij).elim
    · exact (hiS (Finset.mem_coe.mp hi_in)).elim
  have hTex_w_split := arcWeightOn_add_compl (barrierWeight p) Tex Sy
  rw [hTex_compl, add_zero] at hTex_w_split
  have hTa_res : Tex.restrictVerts (Sy : Set V) = Ta := by
    ext u w
    simp only [Digraph.restrictVerts_adj, Finset.mem_coe, Tex]
    constructor
    · rintro ⟨(h | ⟨_, rfl⟩), _, hw⟩
      · exact h
      · exact (hb hw).elim
    · intro h
      exact ⟨Or.inl h, hTa.supportedOn h⟩
  have hTex_eq := arcWeight_of_isExitingTreeOn (barrierWeight p) hTex (Or.inr ⟨rfl, rfl⟩) hb
  rw [hTa_res] at hTex_eq
  have hU_Ta := (claim2_orient hp hU ha).2
  have hU_Ty := (claim2 hp hyS hTy).2
  have hMr_on : arcWeightOn (barrierWeight p) (mergeTreeStep F y a b) Sy =
      arcWeightOn (barrierWeight p) Tex Sy := by
    rw [hMr_eq]
    exact arcWeightOn_replaceOutArcs_of_subset (barrierWeight p) F Tex Sy Sy Subset.rfl
  rw [hMr_on, hTex_w_split, hTex_eq, hU_Ta, hF_w, hU_Ty, barrierWeight_apply]
  ring

/-- **Global barrier weight update under a merge step**:
`arcWeight (barrierWeight p) (mergeTreeStep F y a b) = arcWeight (barrierWeight p) F + p a b -
p y y`. -/
theorem arcWeight_mergeTreeStep {G : SimpleGraph V} {F : Digraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    {y a b : V} (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b) :
    arcWeight (barrierWeight p) (mergeTreeStep F y a b) =
      arcWeight (barrierWeight p) F + p a b - p y y := by
  have hdesc := mergeTreeStep_isDescendant hFD hF hy ha hb hab
  have hps := hdesc.1.arcWeight_eq_add_sub (barrierWeight p)
  have hsub := arcWeightOn_mergeTreeStep hp hFD hF hy ha hb hab
  linarith

/-- **Optimality of the merge step**: when `(a, b)` with `a ∈ F.enteringTreeFinset y` and
`b ∉ F.enteringTreeFinset y` attains the minimum enlarged barrier weight
`p a b - p y y = min_l (boundaryEdgeMinWeight G p (F.enteringTreeFinset l) - p l l)`, the merged
forest `mergeTreeStep F y a b` is minimal among `(k - 1)`-tree entering forests. -/
theorem mergeTreeStep_mem_minEnteringForestsK {G : SimpleGraph V} {F : Digraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {k : ℕ}
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k)
    {y a b : V} (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b)
    (hmin : ((p a b - p y y : ℝ) : WithTop ℝ) =
      F.enteringRootFinset.inf fun l ↦
        withTopSub (boundaryEdgeMinWeight G p (F.enteringTreeFinset l)) (p l l : WithTop ℝ)) :
    mergeTreeStep F y a b ∈ minEnteringForestsK G.toDigraph (barrierWeight p) (k - 1) := by
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  have hFk_card : F.enteringRootFinset.card = k := (mem_enteringForestsK_iff.mp hFk).2.2
  have hk1 : 1 ≤ k := hFk_card ▸ Finset.card_pos.mpr ⟨y, hy⟩
  have hmem := mergeTreeStep_mem_enteringForestsK_pred hFk hy ha hb hab
  have hcor := inf_inc_eq_boundary_sub_diag hp hk1 hF
  have hw := arcWeight_mergeTreeStep hp (mem_enteringForestsK_iff.mp hFk).1
    (mem_enteringForestsK_iff.mp hFk).2.1 hy ha hb hab
  have hF_w : phi G.toDigraph (barrierWeight p) k = (arcWeight (barrierWeight p) F : WithTop ℝ) :=
    (mem_minEnteringForestsK_iff.mp hF).2.symm
  have hstep : withTopSub (phi G.toDigraph (barrierWeight p) (k - 1))
      (arcWeight (barrierWeight p) F : WithTop ℝ) =
      ((p a b - p y y : ℝ) : WithTop ℝ) := by
    rw [← hF_w, hcor, ← hmin]
  have hphi_le := phi_le_arcWeight (v := barrierWeight p) hmem
  cases hphi : phi G.toDigraph (barrierWeight p) (k - 1) with
  | top =>
    rw [hphi] at hphi_le
    exact absurd hphi_le (not_le_of_gt (WithTop.coe_lt_top _))
  | coe r =>
    rw [hphi, withTopSub_coe_coe, WithTop.coe_eq_coe] at hstep
    rw [mem_minEnteringForestsK_iff]
    refine ⟨hmem, ?_⟩
    rw [hphi, WithTop.coe_eq_coe]
    linarith

/-- **Merged-tree $\lambda^\bullet$ formula**: when the tree rooted at `x` absorbs the tree rooted
at `y` via `F' = mergeTreeStep F y a b` (with `b ∈ F.enteringTreeFinset x`), `x` remains a root of
`F'`, its component vertex set is `F.enteringTreeFinset x ∪ F.enteringTreeFinset y`, and
$\lambda^\bullet_{\mathcal{V}T^{F'}_x} = \lambda^\bullet_{\mathcal{V}T^F_x} +
\lambda^\bullet_{\mathcal{V}T^F_y} + p_{ab} - p_{yy}$. -/
theorem enlarged_lambdaBullet_mergeTreeStep {G : SimpleGraph V} {F : Digraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {k : ℕ}
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k)
    {y x a b : V} (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    (hmin : ((p a b - p y y : ℝ) : WithTop ℝ) =
      F.enteringRootFinset.inf fun l ↦
        withTopSub (boundaryEdgeMinWeight G p (F.enteringTreeFinset l)) (p l l : WithTop ℝ)) :
    let F' := mergeTreeStep F y a b
    x ∈ F'.enteringRootFinset ∧
      (∀ z : V, z ∈ F'.enteringTreeFinset x ↔
        z ∈ F.enteringTreeFinset x ∨ z ∈ F.enteringTreeFinset y) ∧
      lambdaBullet G.toDigraph (barrierWeight p) (F'.enteringTreeFinset x) =
        lambdaBullet G.toDigraph (barrierWeight p) (F.enteringTreeFinset x) +
          lambdaBullet G.toDigraph (barrierWeight p) (F.enteringTreeFinset y) +
          ((p a b - p y y : ℝ) : WithTop ℝ) := by
  intro F'
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  have hF_prop := mem_enteringForestsK_iff.mp hFk
  have hdesc := mergeTreeStep_isDescendant hF_prop.1 hF_prop.2.1 hy ha hb hab
  have hF'_min := mergeTreeStep_mem_minEnteringForestsK hp hF hy ha hb hab hmin
  have hab_F' : F'.Adj a b := mergeTreeStep_adj_exit ha
  have hprop2 := proposition2 hF hy hF'_min hdesc ha hb hab_F' hx hbx
  refine ⟨hprop2.1, hprop2.2.1, ?_⟩
  rw [hprop2.2.2]
  have hlam_y := (property3 hF hy).2.2.1
  have hlam_cir := (theorem2 hF hy hdesc).mp hF'_min |>.1
  have h_on := arcWeightOn_mergeTreeStep hp hF_prop.1 hF_prop.2.1 hy ha hb hab
  have heq_y : lambdaCirc G.toDigraph (barrierWeight p) (F.enteringTreeFinset y) =
      lambdaBullet G.toDigraph (barrierWeight p) (F.enteringTreeFinset y) +
        ((p a b - p y y : ℝ) : WithTop ℝ) := by
    rw [← hlam_cir, h_on, hlam_y, ← WithTop.coe_add]
    exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (by ring)
  rw [heq_y, add_assoc]

end MergeStep

end Papers.arxiv_2504_14484
