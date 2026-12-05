module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. A. Buslov (Vasily Buslov), "Digraphs of potential barriers: properties of their tree
structure and algorithm for constructing minimum spanning forests", arXiv:2504.14484
(2025-04-20), https://arxiv.org/abs/2504.14484. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import «Papers».arxiv_2504_14484.Defs

import Mathlib.Tactic.Linarith

/-!
# Arc Replacement, Subset Minima, Theorem 1, and Proposition 1

This module formalizes Sections 2–3 of V. A. Buslov, *Digraphs of potential barriers: properties
of their tree structure and algorithm for constructing minimum spanning forests*
(`arXiv:2504.14484`, snapshot dated 2025-04-20):

1. **Properties 1 and 2 (Arc replacement, Section 2.1)**:
   `property1`, `property2`, `replaceOutArcs_mem_of_inCutSet`, `replaceOutArcs_pair_of_cut`, and
   the dual component-out-cut preservation lemma `replaceOutArcs_of_outCutSet_eq_empty`.
2. **Property 3 (`[V8, Prop. 2]`, Eq. (6)) and Subset Inequalities**:
   `muBullet_le_lambdaBullet`, `muCirc_le_lambdaCirc`, and `property3`
   ($\mu^{\bullet l}_{\mathcal{S}} = \mu^\bullet_{\mathcal{S}} = \lambda^\bullet_{\mathcal{S}} =
   \lambda^{\bullet l}_{\mathcal{S}} = \Upsilon^F_{\mathcal{S}}$ on tree components of minimal
   forests).
3. **Theorem 1 and Proposition 1 (Section 3, Eqs. (11)–(16))**:
   `theorem1` ($\mu^\circ_{\mathcal{S}} = \lambda^\circ_{\mathcal{S}}$ on tree components of
   minimal forests) and `proposition1` (decomposition of $\lambda^\circ_{\mathcal{S}}$ via
   $\lambda^{\bullet q}_{\mathcal{S}}$ and boundary arc weights).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `property1`, `property2`, `replaceOutArcs_mem_of_inCutSet`, `replaceOutArcs_pair_of_cut`,
  `replaceOutArcs_of_outCutSet_eq_empty`
- `muBullet_le_lambdaBullet`, `muCirc_le_lambdaCirc`, `property3`
- `theorem1`, `exitingArcFinset`, `exitingArcMinWeight`, `lambdaCircAt_eq_lambdaBulletAt_add`,
  `proposition1`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Section 2.1, Properties 1–2: `property1`, `property2`, `replaceOutArcs_mem_of_inCutSet`,
    `replaceOutArcs_pair_of_cut`.
  - Section 2.2, Property 3 (`Eq. 6`): `property3`.
  - Section 3, `Eq. 10`: `muCirc_le_lambdaCirc`; `Eq. line 206`: `muBullet_le_lambdaBullet`.
  - Section 3, Theorem 1 (`Eq. 11`): `theorem1`.
  - Section 3, Proposition 1 (`Eqs. 14–16`): `lambdaCircAt_eq_lambdaBulletAt_add`, `proposition1`.

-/

@[expose] public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2504_14484

section ReplacementHelpers
variable {V : Type*}

private lemma isEnteringForest_liftDigraph {S : Set V} {G : Digraph S}
    (hG : G.IsEnteringForest) : (SimpleGraph.liftDigraph S G).IsEnteringForest := by
  rw [isEnteringForest_iff]
  refine ⟨fun x hx ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
  · have hmap : ∀ {a b : V}, TransGen (SimpleGraph.liftDigraph S G).Adj a b →
        ∃ ha : a ∈ S, ∃ hb : b ∈ S, TransGen G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | single h =>
        obtain ⟨ha, hb, hab⟩ := h
        exact ⟨ha, hb, .single hab⟩
      | @tail c d _ hcd ih =>
        obtain ⟨ha, hc, htr⟩ := ih
        obtain ⟨hc', hd, hcd'⟩ := hcd
        cases Subsingleton.elim hc hc'
        exact ⟨ha, hd, htr.tail hcd'⟩
    obtain ⟨hx₁, hx₂, htr⟩ := hmap hx
    cases Subsingleton.elim hx₁ hx₂
    exact hG.isAcyclic ⟨x, hx₁⟩ htr
  · obtain ⟨hu₁, hv₁, h₁'⟩ := h₁
    obtain ⟨hu₂, hv₂, h₂'⟩ := h₂
    cases Subsingleton.elim hu₁ hu₂
    exact congrArg Subtype.val (hG.eq_of_adj_left h₁' h₂')

/-- Replacing outgoing arcs on a subset `D` not entered by `F` with those of an entering forest
`G` on `S ⊆ V` yields an entering forest on `V`. -/
theorem property1 {F : Digraph V} (hF : F.IsEnteringForest) {S : Set V} {G : Digraph S}
    (hG : G.IsEnteringForest) {D : Set V} (hin : F.inCutSet D = ∅) :
    (F.replaceOutArcs (SimpleGraph.liftDigraph S G) D).IsEnteringForest :=
  hF.replaceOutArcs (isEnteringForest_liftDigraph hG) hin

/-- Two-way arc replacement along `D' ⊆ V(T^F_{rF}) ∩ V(T^G_{rG})` under cut conditions
preserves entering forests. -/
theorem property2 {F G : Digraph V} (hF : F.IsEnteringForest) (hG : G.IsEnteringForest)
    {rF rG : V} {D' : Set V} (hD' : D' ⊆ F.enteringTreeVerts rF ∩ G.enteringTreeVerts rG)
    (hin : G.inCutSet D' = ∅)
    (hout : G.outCutSet D' ⊆ G.enteringTreeVerts rG \ F.enteringTreeVerts rF) :
    (F.replaceOutArcs G D').IsEnteringForest ∧ (G.replaceOutArcs F D').IsEnteringForest :=
  hF.replaceOutArcs_pair hG hD' hin hout

/-- Replacing outgoing arcs on a subset `S` not entered by `F` preserves being a spanning entering
forest of `D`. -/
theorem replaceOutArcs_mem_of_inCutSet {D F G : Digraph V} (hFD : F ≤ D) (hF : F.IsEnteringForest)
    (hGD : G ≤ D) (hG : G.IsEnteringForest) {S : Set V} (hin : F.inCutSet S = ∅) :
    F.replaceOutArcs G S ≤ D ∧ (F.replaceOutArcs G S).IsEnteringForest := by
  refine ⟨fun u w huw ↦ ?_, hF.replaceOutArcs hG hin⟩
  rcases (replaceOutArcs_adj F G S u w).mp huw with ⟨_, h⟩ | ⟨_, h⟩
  · exact hGD h
  · exact hFD h

/-- Two-way replacement along a subset `D'` inside two tree components under incoming/outgoing cut
conditions preserves spanning entering forests of `D`. -/
theorem replaceOutArcs_pair_of_cut {D F G : Digraph V} (hFD : F ≤ D) (hF : F.IsEnteringForest)
    (hGD : G ≤ D) (hG : G.IsEnteringForest) {rF rG : V} {D' : Set V}
    (hD' : D' ⊆ F.enteringTreeVerts rF ∩ G.enteringTreeVerts rG)
    (hin : G.inCutSet D' = ∅)
    (hout : G.outCutSet D' ⊆ G.enteringTreeVerts rG \ F.enteringTreeVerts rF) :
    (F.replaceOutArcs G D' ≤ D ∧ (F.replaceOutArcs G D').IsEnteringForest) ∧
      (G.replaceOutArcs F D' ≤ D ∧ (G.replaceOutArcs F D').IsEnteringForest) := by
  obtain ⟨hFG, hGF⟩ := hF.replaceOutArcs_pair hG hD' hin hout
  refine ⟨⟨fun u w h ↦ ?_, hFG⟩, ⟨fun u w h ↦ ?_, hGF⟩⟩
  · rcases (replaceOutArcs_adj F G D' u w).mp h with ⟨_, hadj⟩ | ⟨_, hadj⟩
    exacts [hGD hadj, hFD hadj]
  · rcases (replaceOutArcs_adj G F D' u w).mp h with ⟨_, hadj⟩ | ⟨_, hadj⟩
    exacts [hFD hadj, hGD hadj]

/-- Dual cut-preservation lemma: if `F` and `G` are entering forests and no arc of `F` leaves `S`,
then `G.replaceOutArcs F S` is also an entering forest. -/
theorem replaceOutArcs_of_outCutSet_eq_empty {F G : Digraph V} (hF : F.IsEnteringForest)
    (hG : G.IsEnteringForest) {S : Set V} (hout : F.outCutSet S = ∅) :
    (G.replaceOutArcs F S).IsEnteringForest := by
  let H := G.replaceOutArcs F S
  rw [isEnteringForest_iff]
  refine ⟨fun x hx ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
  · have hclosed : ∀ {u w : V}, u ∈ S → H.Adj u w → w ∈ S ∧ F.Adj u w := by
      intro u w hu huw
      have hFw : F.Adj u w :=
        ((replaceOutArcs_adj G F S u w).mp huw).elim (·.2) (fun h ↦ (h.1 hu).elim)
      refine ⟨?_, hFw⟩
      by_contra hw
      have hmem : w ∈ F.outCutSet S := ⟨hw, u, hu, hFw⟩
      rw [hout] at hmem
      exact hmem
    have hback : ∀ {u w : V}, u ∉ S → H.Adj u w → G.Adj u w := fun {_ _} hu huw ↦
      ((replaceOutArcs_adj G F S _ _).mp huw).elim (fun h ↦ (hu h.1).elim) (·.2)
    have hinv_S : ∀ {a b : V}, a ∈ S → ReflTransGen H.Adj a b → b ∈ S ∧ ReflTransGen F.Adj a b := by
      intro a b ha hab
      induction hab with
      | refl => exact ⟨ha, .refl⟩
      | @tail c d _ hcd ih =>
        obtain ⟨hd, hcdF⟩ := hclosed ih.1 hcd
        exact ⟨hd, ih.2.tail hcdF⟩
    by_cases hxS : x ∈ S
    · obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
      obtain ⟨hy, hxyF⟩ := hclosed hxS hxy
      obtain ⟨_, hyxF⟩ := hinv_S hy hyx
      exact hF.isAcyclic x (.head' hxyF hyxF)
    · have hnotS : ∀ {a : V}, ReflTransGen H.Adj a x → a ∉ S :=
        fun hax haS ↦ hxS (hinv_S haS hax).1
      have hGwalk : ∀ {a b : V}, ReflTransGen H.Adj a b → ReflTransGen H.Adj b x →
          ReflTransGen G.Adj a b := by
        intro a b hab hbx
        induction hab with
        | refl => exact .refl
        | @tail c d _ hcd ih =>
          have hcx : ReflTransGen H.Adj c x := hbx.head hcd
          exact (ih (hbx.head hcd)).tail (hback (hnotS hcx) hcd)
      obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
      exact hG.isAcyclic x (.head' (hback hxS hxy) (hGwalk hyx .refl))
  · by_cases hu : u ∈ S
    · exact hF.eq_of_adj_left
        (((replaceOutArcs_adj G F S u v₁).mp h₁).elim (·.2) (fun h ↦ (h.1 hu).elim))
        (((replaceOutArcs_adj G F S u v₂).mp h₂).elim (·.2) (fun h ↦ (h.1 hu).elim))
    · exact hG.eq_of_adj_left
        (((replaceOutArcs_adj G F S u v₁).mp h₁).elim (fun h ↦ (hu h.1).elim) (·.2))
        (((replaceOutArcs_adj G F S u v₂).mp h₂).elim (fun h ↦ (hu h.1).elim) (·.2))

private lemma reflTransGen_of_restrictVerts {G : Digraph V} {S : Set V} {x a : V}
    (h : ReflTransGen (G.restrictVerts S).Adj x a) : ReflTransGen G.Adj x a := by
  induction h with
  | refl => exact .refl
  | tail _ hcd ih => exact ih.tail hcd.1

end ReplacementHelpers

section PropertyThreeAndMinima
variable {V : Type*} [Fintype V]

private lemma mem_enteringTreeVerts_of_finset {F : Digraph V} {l r : V}
    (hr : r ∈ F.enteringTreeFinset l) : r ∈ F.enteringTreeVerts l :=
  mem_enteringTreeVerts_iff.mpr (mem_enteringTreeFinset_iff.mp hr)

private lemma eq_of_isSink_of_mem_enteringTreeFinset {F : Digraph V} (hF : F.IsEnteringForest)
    {l r : V} (hl : F.IsSink l) (hr : F.IsSink r) (hm : r ∈ F.enteringTreeFinset l) :
    r = l :=
  hF.eq_root_of_mem_enteringTreeVerts hr hl (self_mem_enteringTreeVerts F r)
    (mem_enteringTreeVerts_of_finset hm)

/-- For an arbitrary vertex subset `S`, the forest-like rooted minimum $\mu^\bullet_{\mathcal{S}}$
is at most the tree-like minimum $\lambda^\bullet_{\mathcal{S}}$. -/
theorem muBullet_le_lambdaBullet (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    muBullet D v S ≤ lambdaBullet D v S := by
  rw [lambdaBullet_eq_inf_union]
  refine Finset.le_inf fun T hT ↦ ?_
  rcases mem_enteringTreesOnUnion_iff.mp hT with ⟨q, hqS, hTq⟩
  have hT_mem : T ∈ enteringForestsBulletAt D S q := by
    rw [mem_enteringForestsBulletAt_iff]
    refine ⟨hTq.le, hTq.isEnteringForest, hqS, hTq.isSink, fun r hrS hrs ↦ ?_⟩
    exact (hrs.eq_of_reflTransGen (hTq.reaches hrS)).symm
  have hle : muBullet D v S ≤ muBulletAt D v S q := Finset.inf_le hqS
  have hle2 : muBulletAt D v S q ≤ (arcWeightOn v T S : WithTop ℝ) := Finset.inf_le hT_mem
  rw [arcWeightOn_eq_arcWeight_of_supportedOn v hTq.supportedOn] at hle2
  exact le_trans hle hle2

/-- For an arbitrary vertex subset `S`, the root-free forest-like minimum
$\mu^\circ_{\mathcal{S}}$ is at most the exiting-tree minimum $\lambda^\circ_{\mathcal{S}}$. -/
theorem muCirc_le_lambdaCirc (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    muCirc D v S ≤ lambdaCirc D v S := by
  refine Finset.le_inf fun T hT ↦ ?_
  rcases mem_exitingTreesOnUnion_iff.mp hT with ⟨q, _, hTq⟩
  obtain ⟨r, hrS, hTr, _⟩ := hTq
  have hT_circ : T ∈ enteringForestsCirc D S := by
    rw [mem_enteringForestsCirc_iff]
    refine ⟨hTr.le, hTr.isEnteringForest, fun u huS hus ↦ ?_⟩
    have hur : ReflTransGen T.Adj u r := hTr.reaches (Or.inr (Finset.mem_coe.mpr huS))
    have hur_eq : u = r := (hus.eq_of_reflTransGen hur).symm
    exact hrS (hur_eq ▸ huS)
  have hle : muCirc D v S ≤ (arcWeightOn v T S : WithTop ℝ) := Finset.inf_le hT_circ
  have hsupp_T : T.SupportedOn (insert r (S : Set V)) := hTr.supportedOn
  have hw_eq : arcWeightOn v T S = arcWeight v T := by
    classical
    have hcompl : arcWeightOn v T (Finset.univ \ S) = 0 := by
      simp only [arcWeightOn_def]
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      refine ite_eq_right fun hij : T.Adj i j ↦ ?_
      rcases Set.mem_insert_iff.mp (hsupp_T hij).1 with rfl | hi_in
      · exact (hTr.isSink j hij).elim
      · exact (hiS (Finset.mem_coe.mp hi_in)).elim
    have htot := arcWeightOn_add_compl v T S
    linarith
  rw [hw_eq] at hle
  exact hle

/-- On the vertex set `S = V(T^F_l)` of any tree in a minimal entering forest
`F ∈ \tilde{\mathcal{F}}^k`,
$\mu^{\bullet l}_{\mathcal{S}} = \mu^\bullet_{\mathcal{S}} = \lambda^\bullet_{\mathcal{S}} =
\lambda^{\bullet l}_{\mathcal{S}} = \Upsilon^F_{\mathcal{S}}$. -/
theorem property3 {D F : Digraph V} {v : V → V → ℝ} {k : ℕ}
    (hF : F ∈ minEnteringForestsK D v k) {l : V} (hl : l ∈ F.enteringRootFinset) :
    let S := F.enteringTreeFinset l
    muBulletAt D v S l = (arcWeightOn v F S : WithTop ℝ) ∧
      muBullet D v S = (arcWeightOn v F S : WithTop ℝ) ∧
      lambdaBullet D v S = (arcWeightOn v F S : WithTop ℝ) ∧
      lambdaBulletAt D v S l = (arcWeightOn v F S : WithTop ℝ) := by
  classical
  intro S
  rw [isMinEnteringForestK_iff_forall] at hF
  obtain ⟨hFk, hFmin⟩ := hF
  rw [mem_enteringForestsK_iff] at hFk
  obtain ⟨hFD, hF_ef, hF_card⟩ := hFk
  have hl_sink : F.IsSink l := mem_enteringRootFinset_iff.mp hl
  have hlS : l ∈ S := mem_enteringTreeFinset_iff.mpr .refl
  have hF_in_bullet : F ∈ enteringForestsBulletAt D S l := by
    rw [mem_enteringForestsBulletAt_iff]
    refine ⟨hFD, hF_ef, hlS, hl_sink, fun r hrS hrs ↦ ?_⟩
    exact eq_of_isSink_of_mem_enteringTreeFinset hF_ef hl_sink hrs hrS
  have hmu_le : muBullet D v S ≤ (arcWeightOn v F S : WithTop ℝ) :=
    le_trans (Finset.inf_le hlS) (Finset.inf_le hF_in_bullet)
  have hle_mu : (arcWeightOn v F S : WithTop ℝ) ≤ muBullet D v S := by
    refine Finset.le_inf fun q hqS ↦ Finset.le_inf fun G hG ↦ ?_
    rw [mem_enteringForestsBulletAt_iff] at hG
    obtain ⟨hGD, hG_ef, _, hq_sink, hG_uniq⟩ := hG
    have hin : F.inCutSet (S : Set V) = ∅ := by
      dsimp only [S]; rw [coe_enteringTreeFinset]
      exact F.inCutSet_enteringTreeVerts_eq_empty l
    let H := F.replaceOutArcs G (S : Set V)
    have hH := replaceOutArcs_mem_of_inCutSet hFD hF_ef hGD hG_ef hin
    have hH_roots : H.enteringRootFinset = insert q (F.enteringRootFinset.erase l) := by
      ext r
      simp only [mem_enteringRootFinset_iff, isSink_replaceOutArcs_iff, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_erase, H]
      constructor
      · rintro (⟨hrS, hrG⟩ | ⟨hrS, hrF⟩)
        · exact Or.inl (hG_uniq r hrS hrG)
        · exact Or.inr ⟨fun h ↦ hrS (h ▸ hlS), hrF⟩
      · rintro (rfl | ⟨hrl, hrF⟩)
        · exact Or.inl ⟨hqS, hq_sink⟩
        · exact Or.inr ⟨fun hm ↦
            hrl (eq_of_isSink_of_mem_enteringTreeFinset hF_ef hl_sink hrF hm), hrF⟩
    have hq_not_erase : q ∉ F.enteringRootFinset.erase l := by
      intro hm
      have hql : q ≠ l := (Finset.mem_erase.mp hm).1
      have hqF : F.IsSink q := mem_enteringRootFinset_iff.mp (Finset.mem_erase.mp hm).2
      exact hql (eq_of_isSink_of_mem_enteringTreeFinset hF_ef hl_sink hqF hqS)
    have hH_card : H.enteringRootFinset.card = k := by
      rw [hH_roots, Finset.card_insert_of_notMem hq_not_erase,
        Finset.card_erase_of_mem hl, hF_card]
      have hpos : 0 < F.enteringRootFinset.card := Finset.card_pos.mpr ⟨l, hl⟩
      omega
    have hH_mem : H ∈ enteringForestsK D k :=
      mem_enteringForestsK_iff.mpr ⟨hH.1, hH.2, hH_card⟩
    have hle := hFmin H hH_mem
    rw [arcWeight_replaceOutArcs] at hle
    exact WithTop.coe_le_coe.mpr (by linarith)
  have hmu_eq : muBullet D v S = (arcWeightOn v F S : WithTop ℝ) :=
    le_antisymm hmu_le hle_mu
  have hmuAt_eq : muBulletAt D v S l = (arcWeightOn v F S : WithTop ℝ) := by
    refine le_antisymm (Finset.inf_le hF_in_bullet) ?_
    rw [← hmu_eq]
    exact Finset.inf_le hlS
  have hTl_tree : D.IsEnteringTreeOn (S : Set V) l (F.restrictVerts (S : Set V)) := by
    have hbase := hF_ef.isEnteringTreeOn_enteringTreeVerts hl_sink
    rw [← coe_enteringTreeFinset F l] at hbase
    exact ⟨le_trans (F.restrictVerts_le _) hFD, hbase.2.1, hbase.2.2.1,
      hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2⟩
  have hTl_w : arcWeight v (F.restrictVerts (S : Set V)) = arcWeightOn v F S := by
    have hout : F.outCutSet (S : Set V) = ∅ := by
      dsimp only [S]; rw [coe_enteringTreeFinset]
      exact hF_ef.outCutSet_enteringTreeVerts_eq_empty hl_sink
    exact (arcWeightOn_eq_arcWeight_restrictVerts v F S hout).symm
  have hlamAt_le : lambdaBulletAt D v S l ≤ (arcWeightOn v F S : WithTop ℝ) := by
    rw [← hTl_w]
    exact Finset.inf_le (mem_enteringTreesOn_iff.mpr hTl_tree)
  have hlam_le : lambdaBullet D v S ≤ lambdaBulletAt D v S l := Finset.inf_le hlS
  have hmu_lam := muBullet_le_lambdaBullet D v S
  rw [hmu_eq] at hmu_lam
  refine ⟨hmuAt_eq, hmu_eq, le_antisymm (le_trans hlam_le hlamAt_le) hmu_lam,
    le_antisymm hlamAt_le (le_trans hmu_lam hlam_le)⟩

end PropertyThreeAndMinima

section TheoremOneAndPropOne
variable {V : Type*} [Fintype V]

/-- On the vertex set `S = V(T^F_s)` of any tree in a minimal entering forest
`F ∈ \tilde{\mathcal{F}}^k`, the root-free forest minimum $\mu^\circ_{\mathcal{S}}$ equals the
exiting-tree minimum $\lambda^\circ_{\mathcal{S}}$. -/
theorem theorem1 {D F : Digraph V} {v : V → V → ℝ} {k : ℕ}
    (hF : F ∈ minEnteringForestsK D v k) {s : V} (hs : s ∈ F.enteringRootFinset) :
    let S := F.enteringTreeFinset s
    muCirc D v S = lambdaCirc D v S := by
  classical
  intro S
  refine le_antisymm (muCirc_le_lambdaCirc D v S) ?_
  by_cases hne : (enteringForestsCirc D S).Nonempty
  · obtain ⟨G₀, hG₀, hG₀_eq⟩ := Finset.exists_mem_eq_inf (enteringForestsCirc D S) hne
      (fun G ↦ (arcWeightOn v G S : WithTop ℝ))
    have hmu_eq : muCirc D v S = (arcWeightOn v G₀ S : WithTop ℝ) := hG₀_eq
    rw [mem_enteringForestsCirc_iff] at hG₀
    obtain ⟨hG₀D, hG₀_ef, hG₀_nosink⟩ := hG₀
    let G := (⊥ : Digraph V).replaceOutArcs G₀ (S : Set V)
    have hGD : G ≤ D := fun u w huw ↦ by
      rcases (replaceOutArcs_adj ⊥ G₀ (S : Set V) u w).mp huw with ⟨_, h⟩ | ⟨_, h⟩
      · exact hG₀D h
      · exact False.elim h
    have hin_bot : (⊥ : Digraph V).inCutSet (S : Set V) = ∅ := by ext u; simp
    have hG_ef : G.IsEnteringForest := isEnteringForest_bot.replaceOutArcs hG₀_ef hin_bot
    have hG_adj_out : ∀ {u w : V}, G.Adj u w → u ∈ S := by
      intro u w huw
      rcases (replaceOutArcs_adj ⊥ G₀ (S : Set V) u w).mp huw with ⟨hu, _⟩ | ⟨_, h⟩
      · exact Finset.mem_coe.mp hu
      · exact False.elim h
    have hG_w : arcWeightOn v G S = arcWeightOn v G₀ S :=
      arcWeightOn_replaceOutArcs_of_subset v ⊥ G₀ S S Subset.rfl
    have hF_prop3 := property3 hF hs
    have hFk := (mem_minEnteringForestsK_iff.mp hF).1
    rw [mem_enteringForestsK_iff] at hFk
    obtain ⟨hFD, hF_ef, _⟩ := hFk
    have hs_sink : F.IsSink s := mem_enteringRootFinset_iff.mp hs
    have hsS : s ∈ S := mem_enteringTreeFinset_iff.mpr .refl
    let GS := G.restrictVerts (S : Set V)
    have hGS_ef : GS.IsEnteringForest := hG_ef.restrictVerts (S : Set V)
    obtain ⟨a, ⟨ha_sink, hsa⟩, _⟩ := hGS_ef.existsUnique_root_reflTransGen s
    have haS : a ∈ S := by
      rcases Relation.ReflTransGen.cases_tail hsa with rfl | ⟨c, _, hca⟩
      · exact hsS
      · exact Finset.mem_coe.mp hca.2.2
    have ha_nonsink_G : ¬ G.IsSink a := by
      intro hsink
      apply hG₀_nosink a haS
      intro w hw
      exact hsink w (Or.inl ⟨haS, hw⟩)
    rw [isSink_iff] at ha_nonsink_G; push Not at ha_nonsink_G
    obtain ⟨b, hab⟩ := ha_nonsink_G
    have hbS : b ∉ S := fun hb ↦ ha_sink b ⟨hab, haS, hb⟩
    let D_set : Set V := GS.enteringTreeVerts a
    let D' : Finset V := GS.enteringTreeFinset a
    have hD'_coe : (D' : Set V) = D_set := coe_enteringTreeFinset GS a
    have hsD : s ∈ D_set := hsa
    have hDS : D_set ⊆ (S : Set V) := by
      intro x hx
      rcases Relation.ReflTransGen.cases_head (mem_enteringTreeVerts_iff.mp hx) with
        rfl | ⟨c, hxc, _⟩
      · exact Finset.mem_coe.mpr haS
      · exact hxc.2.1
    have hDG : D_set ⊆ G.enteringTreeVerts b := fun x hx ↦
      (reflTransGen_of_restrictVerts (mem_enteringTreeVerts_iff.mp hx)).tail hab
    have hDF : D_set ⊆ F.enteringTreeVerts s ∩ G.enteringTreeVerts b := fun x hx ↦
      ⟨mem_enteringTreeVerts_of_finset (Finset.mem_coe.mp (hDS hx)), hDG hx⟩
    have hG_inCut : G.inCutSet D_set = ∅ := by
      ext u
      simp only [mem_inCutSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro huD w hwD huw
      have huS : u ∈ (S : Set V) := Finset.mem_coe.mpr (hG_adj_out huw)
      have hwS : w ∈ (S : Set V) := hDS hwD
      exact huD (ReflTransGen.head ⟨huw, huS, hwS⟩ hwD)
    have hG_outCut : G.outCutSet D_set ⊆ G.enteringTreeVerts b \ F.enteringTreeVerts s := by
      intro w ⟨hwD, u, huD, huw⟩
      have hu_eq_a : u = a := by
        by_contra hne
        cases huD using Relation.ReflTransGen.head_induction_on with
        | refl => exact hne rfl
        | @head _ z huz hza =>
          have hwz : w = z := hG_ef.eq_of_adj_left huw huz.1
          exact hwD (hwz ▸ hza)
      subst hu_eq_a
      have hwb : w = b := hG_ef.eq_of_adj_left huw hab
      subst hwb
      refine ⟨.refl, ?_⟩
      simpa [S] using hbS
    obtain ⟨hQ_pair, hR_pair⟩ := replaceOutArcs_pair_of_cut hFD hF_ef hGD hG_ef hDF
      hG_inCut hG_outCut
    let Q := F.replaceOutArcs G D_set
    let R := G.replaceOutArcs F D_set
    have hR_bullet : R ∈ enteringForestsBulletAt D S s := by
      rw [mem_enteringForestsBulletAt_iff]
      refine ⟨hR_pair.1, hR_pair.2, hsS, ?_, fun r hrS hrs ↦ ?_⟩
      · rw [isSink_replaceOutArcs_iff]; exact Or.inl ⟨hsD, hs_sink⟩
      · rw [isSink_replaceOutArcs_iff] at hrs
        rcases hrs with ⟨_, hrF⟩ | ⟨_, hrG⟩
        · exact eq_of_isSink_of_mem_enteringTreeFinset hF_ef hs_sink hrF hrS
        · exfalso
          apply hG₀_nosink r hrS
          intro w hw
          exact hrG w (Or.inl ⟨hrS, hw⟩)
    have hF_le_R : arcWeightOn v F S ≤ arcWeightOn v R S := by
      have hle : muBulletAt D v S s ≤ (arcWeightOn v R S : WithTop ℝ) := Finset.inf_le hR_bullet
      have hmu_le_R : muBullet D v S ≤ (arcWeightOn v R S : WithTop ℝ) :=
        le_trans (Finset.inf_le hsS) hle
      rw [hF_prop3.2.1] at hmu_le_R
      exact WithTop.coe_le_coe.mp hmu_le_R
    let T := (⊥ : Digraph V).replaceOutArcs Q (S : Set V)
    have hT_adj_iff : ∀ u w : V, T.Adj u w ↔ u ∈ S ∧ Q.Adj u w := by
      intro u w; simp [T, replaceOutArcs_adj]
    have hQ_out_D : ∀ {u w : V}, u ∈ S → u ∉ D_set → Q.Adj u w → w ∈ S := by
      intro u w huS huD huw
      have hFw : F.Adj u w :=
        ((replaceOutArcs_adj F G D_set u w).mp huw).elim (fun h ↦ (huD h.1).elim) (·.2)
      by_contra hwS
      have hmem : w ∈ F.outCutSet (S : Set V) := ⟨hwS, u, huS, hFw⟩
      have hout : F.outCutSet (S : Set V) = ∅ := by
        dsimp only [S]; rw [coe_enteringTreeFinset]
        exact hF_ef.outCutSet_enteringTreeVerts_eq_empty hs_sink
      rw [hout] at hmem
      exact hmem
    have hQ_out_a : ∀ {u w : V}, u ∈ D_set → u ≠ a → Q.Adj u w → w ∈ D_set := by
      intro u w huD hua huw
      have hGw : G.Adj u w :=
        ((replaceOutArcs_adj F G D_set u w).mp huw).elim (·.2) (fun h ↦ (h.1 huD).elim)
      cases huD using Relation.ReflTransGen.head_induction_on with
      | refl => exact (hua rfl).elim
      | @head _ z huz hza =>
        have hwz : w = z := hG_ef.eq_of_adj_left hGw huz.1
        exact hwz ▸ hza
    have hQ_res_tree : D.IsEnteringTreeOn (S : Set V) a (T.restrictVerts (S : Set V)) := by
      refine ⟨?_, supportedOn_restrictVerts _ _, ?_, haS, ?_, fun x hxS ↦ ?_⟩
      · intro u w huw
        exact hQ_pair.1 ((hT_adj_iff u w).mp huw.1).2
      · exact (isEnteringForest_bot.replaceOutArcs hQ_pair.2 hin_bot).restrictVerts _
      · intro w hwa
        have hQa : Q.Adj a w := ((hT_adj_iff a w).mp hwa.1).2
        have hGa : G.Adj a w :=
          ((replaceOutArcs_adj F G D_set a w).mp hQa).elim (·.2) (fun h ↦ (h.1 .refl).elim)
        have hwb : w = b := hG_ef.eq_of_adj_left hGa hab
        exact hbS (hwb ▸ hwa.2.2)
      · have hD_reach : ∀ {x : V}, x ∈ D_set →
            ReflTransGen (T.restrictVerts (S : Set V)).Adj x a := by
          intro x hx
          induction hx using Relation.ReflTransGen.head_induction_on with
          | refl => exact .refl
          | @head c d hcd hda ih =>
            have hcD : c ∈ D_set := .head hcd hda
            have hcS : c ∈ (S : Set V) := hDS hcD
            have hdS : d ∈ (S : Set V) := hDS hda
            have hcQ : Q.Adj c d :=
              ((replaceOutArcs_adj F G D_set c d).mpr (Or.inl ⟨hcD, hcd.1⟩))
            exact .head ⟨(hT_adj_iff c d).mpr ⟨hcS, hcQ⟩, hcS, hdS⟩ ih
        have hF_reach : ∀ {x : V}, ReflTransGen F.Adj x s →
            ReflTransGen (T.restrictVerts (S : Set V)).Adj x a := by
          intro x hxs
          induction hxs using Relation.ReflTransGen.head_induction_on with
          | refl => exact hD_reach hsD
          | @head c d hcd hds ih =>
            by_cases hcD : c ∈ D_set
            · exact hD_reach hcD
            · have hcS : c ∈ S := mem_enteringTreeFinset_iff.mpr (.head hcd hds)
              have hdS : d ∈ S := mem_enteringTreeFinset_iff.mpr hds
              have hcQ : Q.Adj c d :=
                (replaceOutArcs_adj F G D_set c d).mpr (Or.inr ⟨hcD, hcd⟩)
              exact .head ⟨(hT_adj_iff c d).mpr ⟨hcS, hcQ⟩, hcS, hdS⟩ ih
        exact hF_reach (mem_enteringTreeFinset_iff.mp hxS)
    have hT_exiting : IsExitingTreeOn D S a T := by
      rw [isExitingTreeOn_iff_exists_restrictVerts]
      have hDab : D.Adj a b := hG₀D (by
        rcases (replaceOutArcs_adj ⊥ G₀ (S : Set V) a b).mp hab with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact False.elim h)
      refine ⟨haS, b, hbS, hDab, hQ_res_tree, fun u w ↦ ?_⟩
      constructor
      · intro huw
        obtain ⟨huS, huQ⟩ := (hT_adj_iff u w).mp huw
        by_cases hwS : w ∈ S
        · exact Or.inl ⟨huw, huS, hwS⟩
        · have huD : u ∈ D_set := by
            by_contra hu_not
            exact hwS (hQ_out_D huS hu_not huQ)
          have hua : u = a := by
            by_contra hne
            exact hwS (Finset.mem_coe.mp (hDS (hQ_out_a huD hne huQ)))
          subst hua
          have hGa : G.Adj u w :=
            ((replaceOutArcs_adj F G D_set u w).mp huQ).elim (·.2) (fun h ↦ (h.1 .refl).elim)
          exact Or.inr ⟨rfl, hG_ef.eq_of_adj_left hGa hab⟩
      · rintro (hrest | ⟨hua, hwb⟩)
        · exact hrest.1
        · rw [hua, hwb]
          exact (hT_adj_iff a b).mpr ⟨haS, (replaceOutArcs_adj F G D_set a b).mpr
            (Or.inl ⟨.refl, hab⟩)⟩
    have hT_mem : T ∈ exitingTreesOnUnion D S :=
      mem_exitingTreesOnUnion_iff.mpr ⟨a, haS, hT_exiting⟩
    have hlam_le : lambdaCirc D v S ≤ (arcWeight v T : WithTop ℝ) := Finset.inf_le hT_mem
    have hT_w : arcWeight v T = arcWeightOn v Q S := by
      have hcompl : arcWeightOn v T (Finset.univ \ S) = 0 := by
        simp only [arcWeightOn_def]
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        exact ite_eq_right fun hij ↦ (hiS ((hT_adj_iff i j).mp hij).1).elim
      have hTS : arcWeightOn v T S = arcWeightOn v Q S :=
        arcWeightOn_congr fun i hi j ↦ by simp [hT_adj_iff, hi]
      have htot := arcWeightOn_add_compl v T S
      linarith
    have hD'_sub : D' ⊆ S := Finset.coe_subset.mp (hD'_coe.symm ▸ hDS)
    have hQR_sum :
        arcWeightOn v Q S + arcWeightOn v R S = arcWeightOn v F S + arcWeightOn v G S := by
      have h1 := arcWeightOn_add_sdiff v Q hD'_sub
      have h2 := arcWeightOn_add_sdiff v R hD'_sub
      have h3 := arcWeightOn_add_sdiff v F hD'_sub
      have h4 := arcWeightOn_add_sdiff v G hD'_sub
      have hQD' : arcWeightOn v Q D' = arcWeightOn v G D' :=
        arcWeightOn_congr fun i hi j ↦ by
          have hiD : i ∈ D_set := hD'_coe ▸ hi
          simp [Q, replaceOutArcs_adj, hiD]
      have hRD' : arcWeightOn v R D' = arcWeightOn v F D' :=
        arcWeightOn_congr fun i hi j ↦ by
          have hiD : i ∈ D_set := hD'_coe ▸ hi
          simp [R, replaceOutArcs_adj, hiD]
      have hQs : arcWeightOn v Q (S \ D') = arcWeightOn v F (S \ D') :=
        arcWeightOn_congr fun i hi j ↦ by
          have hiD : i ∉ D_set := hD'_coe ▸ (Finset.mem_sdiff.mp hi).2
          simp [Q, replaceOutArcs_adj, hiD]
      have hRs : arcWeightOn v R (S \ D') = arcWeightOn v G (S \ D') :=
        arcWeightOn_congr fun i hi j ↦ by
          have hiD : i ∉ D_set := hD'_coe ▸ (Finset.mem_sdiff.mp hi).2
          simp [R, replaceOutArcs_adj, hiD]
      linarith
    have hQ_le_G : arcWeightOn v Q S ≤ arcWeightOn v G S := by linarith
    rw [hT_w] at hlam_le
    rw [hmu_eq, ← hG_w]
    exact le_trans hlam_le (WithTop.coe_le_coe.mpr hQ_le_G)
  · have hbot : muCirc D v S = ⊤ := by
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [muCirc, hne]
    simp [hbot]

/-- Boundary vertices outside `S` reachable by a single arc of `D` from `q`. -/
noncomputable def exitingArcFinset (D : Digraph V) (S : Finset V) (q : V) : Finset V :=
  @Finset.filter V (fun r ↦ r ∉ S ∧ D.Adj q r) (Classical.decPred _) Finset.univ

@[simp] theorem mem_exitingArcFinset_iff {D : Digraph V} {S : Finset V} {q r : V} :
    r ∈ exitingArcFinset D S q ↔ r ∉ S ∧ D.Adj q r := by
  simp [exitingArcFinset]

/-- Minimum boundary arc weight $\min_{r \notin \mathcal{S}, (q, r) \in \mathcal{A}D} v_{qr}$
(Eqs. (14) and (16)), defaulting to `⊤` when no arc leaves `q` to $\overline{\mathcal{S}}$. -/
noncomputable def exitingArcMinWeight (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    WithTop ℝ :=
  (exitingArcFinset D S q).inf fun r ↦ (v q r : WithTop ℝ)

lemma exitingArcMinWeight_def (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    exitingArcMinWeight D v S q =
      (exitingArcFinset D S q).inf fun r ↦ (v q r : WithTop ℝ) := rfl

/-- Decomposition of the rooted exiting-tree minimum: $\lambda^{\circ q}_{\mathcal{S}} =
\lambda^{\bullet q}_{\mathcal{S}} + \min_{r \notin \mathcal{S}, (q,r) \in \mathcal{A}D} v_{qr}$.
-/
theorem lambdaCircAt_eq_lambdaBulletAt_add (D : Digraph V) (v : V → V → ℝ) (S : Finset V)
    (q : V) :
    lambdaCircAt D v S q = lambdaBulletAt D v S q + exitingArcMinWeight D v S q := by
  classical
  by_cases hqS : q ∈ S
  · refine le_antisymm ?_ ?_
    · rw [lambdaBulletAt, finset_inf_add_const]
      refine Finset.le_inf fun T₀ hT₀ ↦ ?_
      rw [mem_enteringTreesOn_iff] at hT₀
      rw [exitingArcMinWeight, add_comm, finset_inf_add_const]
      refine Finset.le_inf fun r hr ↦ ?_
      rw [mem_exitingArcFinset_iff] at hr
      let T : Digraph V := ⟨fun u w ↦ T₀.Adj u w ∨ (u = q ∧ w = r)⟩
      have hT_res : T.restrictVerts (S : Set V) = T₀ := by
        ext u w
        simp only [Digraph.restrictVerts_adj, Finset.mem_coe, T]
        constructor
        · rintro ⟨(h | ⟨_, rfl⟩), _, hw⟩
          · exact h
          · exact (hr.1 hw).elim
        · intro h
          exact ⟨Or.inl h, hT₀.supportedOn h⟩
      have hT_mem : T ∈ exitingTreesOn D S q := by
        rw [mem_exitingTreesOn_iff, isExitingTreeOn_iff_exists_restrictVerts]
        refine ⟨hqS, r, hr.1, hr.2, hT_res ▸ hT₀, fun u w ↦ ?_⟩
        rw [hT_res]
      have hT_w : arcWeight v T = arcWeight v T₀ + v q r := by
        have hqr : T.Adj q r := Or.inr ⟨rfl, rfl⟩
        have hw := arcWeight_of_isExitingTreeOn v (mem_exitingTreesOn_iff.mp hT_mem) hqr hr.1
        rwa [hT_res] at hw
      have hle : lambdaCircAt D v S q ≤ (arcWeight v T : WithTop ℝ) := Finset.inf_le hT_mem
      rw [hT_w] at hle
      simpa [add_comm] using hle
    · refine Finset.le_inf fun T hT ↦ ?_
      rw [mem_exitingTreesOn_iff, isExitingTreeOn_iff_exists_restrictVerts] at hT
      obtain ⟨_, r, hrS, hDqr, hTq, harcs⟩ := hT
      have hT₀_mem : T.restrictVerts (S : Set V) ∈ enteringTreesOn D S q :=
        mem_enteringTreesOn_iff.mpr hTq
      have hr_mem : r ∈ exitingArcFinset D S q := mem_exitingArcFinset_iff.mpr ⟨hrS, hDqr⟩
      have hTqr : T.Adj q r := (harcs q r).mpr (Or.inr ⟨rfl, rfl⟩)
      have hT_w : arcWeight v T = arcWeight v (T.restrictVerts (S : Set V)) + v q r :=
        arcWeight_of_isExitingTreeOn v
          (isExitingTreeOn_iff_exists_restrictVerts.mpr ⟨hqS, r, hrS, hDqr, hTq, harcs⟩)
          hTqr hrS
      have h1 : lambdaBulletAt D v S q ≤
          (arcWeight v (T.restrictVerts (S : Set V)) : WithTop ℝ) := Finset.inf_le hT₀_mem
      have h2 : exitingArcMinWeight D v S q ≤ (v q r : WithTop ℝ) := Finset.inf_le hr_mem
      have hsum := add_le_add h1 h2
      simpa [hT_w] using hsum
  · have h1 : exitingTreesOn D S q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rw [mem_exitingTreesOn_iff, isExitingTreeOn_iff_exists_restrictVerts] at hT
      exact hqS hT.1
    have h2 : enteringTreesOn D S q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rw [mem_enteringTreesOn_iff] at hT
      exact hqS hT.root_mem
    simp [lambdaCircAt, lambdaBulletAt, h1, h2]

/-- Root-minimized decomposition of the exiting-tree minimum:
$\lambda^\circ_{\mathcal{S}} = \min_{q \in \mathcal{S}}
(\lambda^{\bullet q}_{\mathcal{S}} + \min_{r \notin \mathcal{S}, (q,r) \in \mathcal{A}D} v_{qr})$.
-/
theorem proposition1 (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    lambdaCirc D v S =
      S.inf fun q ↦ lambdaBulletAt D v S q + exitingArcMinWeight D v S q := by
  rw [lambdaCirc_eq_inf_lambdaCircAt]
  refine Finset.inf_congr rfl fun q _ ↦ lambdaCircAt_eq_lambdaBulletAt_add D v S q

end TheoremOneAndPropOne

end Papers.arxiv_2504_14484
