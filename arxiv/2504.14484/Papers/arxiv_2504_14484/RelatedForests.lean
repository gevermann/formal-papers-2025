module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. A. Buslov (Vasily Buslov), "Digraphs of potential barriers: properties of their tree
structure and algorithm for constructing minimum spanning forests", arXiv:2504.14484
(2025-04-20), https://arxiv.org/abs/2504.14484. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import «Papers».arxiv_2504_14484.SubsetMinima

import Mathlib.Tactic.Linarith

/-!
# Related Minimal Entering Forests, Step Increment, and Weight Recalculation

This module formalizes Sections 4–5 of V. A. Buslov, *Digraphs of potential barriers: properties
of their tree structure and algorithm for constructing minimum spanning forests*
(`arXiv:2504.14484`, snapshot dated 2025-04-20), proving Properties 4–5 and Theorems/Propositions
of Sections 4–5 completely in Lean under standard Lean axioms:

1. **Property 5 (`[V8, Thm. 2]`, Eqs. (15)–(16))**: `property5`, the necessary and sufficient
   criterion for a pseudo-descendant $G \in \mathcal{P}^F_j$ to lie in $\tilde{\mathcal{F}}^{k-1}$.
2. **Theorem 2 (`Eq. 17`)**: `theorem2`, the corresponding criterion for a descendant
   $G \in \mathcal{R}^F_y$ in terms of $\lambda^\circ$ and $\lambda^\bullet$.
3. **Corollary 1 (`Eq. 18`)**: `corollary1`, the step weight increment formula
   $\phi^{k-1} - \phi^k = \min_{l \in \mathcal{K}_F}
   (\lambda^\circ_{\mathcal{V}T^F_l} - \lambda^\bullet_{\mathcal{V}T^F_l})$.
4. **Property 4 (`[V6, Thm. 2]`, `line 417`)**: `property4_forward` and `property4_backward`,
   showing every forest in $\tilde{\mathcal{F}}^k$ has a descendant in $\tilde{\mathcal{F}}^{k-1}$
   and every forest in $\tilde{\mathcal{F}}^{k-1}$ has an ancestor in $\tilde{\mathcal{F}}^k$.
5. **Proposition 2 (`Section 5, Eq. 19`)**: `proposition2`, recalculating
   $\lambda^\bullet_{\mathcal{V}T^G_x} = \lambda^\bullet_{\mathcal{V}T^F_x} +
   \lambda^\circ_{\mathcal{V}T^F_y}$ upon merging two tree components.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `property5`, `theorem2`, `corollary1`, `property4_forward`, `property4_backward`, `proposition2`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Section 4, Property 4 (`line 417`): `property4_forward`, `property4_backward`.
  - Section 4, Property 5 (`Eqs. 15–16`): `property5`.
  - Section 4, Theorem 2 (`Eq. 17`): `theorem2`.
  - Section 4, Corollary 1 (`Eq. 18`): `corollary1`.
  - Section 5, Proposition 2 (`Eq. 19`): `proposition2`.

-/

@[expose] public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2504_14484

section SharedHelpers
variable {V : Type*} [Fintype V]

private lemma mem_enteringTreeVerts_of_finset {F : Digraph V} {l r : V}
    (hr : r ∈ F.enteringTreeFinset l) : r ∈ F.enteringTreeVerts l :=
  mem_enteringTreeVerts_iff.mpr (mem_enteringTreeFinset_iff.mp hr)

private lemma eq_of_isSink_of_mem_enteringTreeFinset {F : Digraph V} (hF : F.IsEnteringForest)
    {l r : V} (hl : F.IsSink l) (hr : F.IsSink r) (hm : r ∈ F.enteringTreeFinset l) :
    r = l :=
  hF.eq_root_of_mem_enteringTreeVerts hr hl (self_mem_enteringTreeVerts F r)
    (mem_enteringTreeVerts_of_finset hm)

private lemma exists_root_disjoint_enteringTreeFinset {D F H : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (hF : F ∈ enteringForestsK D k) (hH : H ∈ enteringForestsK D (k - 1)) :
    ∃ l ∈ F.enteringRootFinset, Disjoint H.enteringRootFinset (F.enteringTreeFinset l) := by
  classical
  rw [mem_enteringForestsK_iff] at hF hH
  obtain ⟨_, hF_ef, hF_card⟩ := hF
  obtain ⟨_, _, hH_card⟩ := hH
  let f : V → V := fun r ↦ F.enteringRoot hF_ef r
  have himg_sub : H.enteringRootFinset.image f ⊆ F.enteringRootFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact mem_enteringRootFinset_iff.mpr (F.enteringRoot_spec hF_ef r).1
  have hlt : (H.enteringRootFinset.image f).card < F.enteringRootFinset.card := by
    have hle := Finset.card_image_le (f := f) (s := H.enteringRootFinset)
    omega
  have hsdiff : (F.enteringRootFinset \ H.enteringRootFinset.image f).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      omega
  obtain ⟨l, hl⟩ := hsdiff
  rw [Finset.mem_sdiff] at hl
  refine ⟨l, hl.1, Finset.disjoint_left.mpr fun r hrH hrS ↦ hl.2 ?_⟩
  refine Finset.mem_image.mpr ⟨r, hrH, ?_⟩
  rw [enteringRoot_eq_iff]
  exact ⟨mem_enteringRootFinset_iff.mp hl.1, mem_enteringTreeFinset_iff.mp hrS⟩

private lemma replaceOutArcs_disjoint_mem {D F H : Digraph V} {k : ℕ}
    (hF : F ∈ enteringForestsK D k) {l : V} (hl : l ∈ F.enteringRootFinset)
    (hH : H ∈ enteringForestsCirc D (F.enteringTreeFinset l)) :
    F.replaceOutArcs H (F.enteringTreeFinset l : Set V) ∈ enteringForestsK D (k - 1) := by
  classical
  rw [mem_enteringForestsK_iff] at hF
  obtain ⟨hFD, hF_ef, hF_card⟩ := hF
  rw [mem_enteringForestsCirc_iff_disjoint] at hH
  obtain ⟨hHD, hH_ef, hdj⟩ := hH
  let Sl := F.enteringTreeFinset l
  have hl_sink : F.IsSink l := mem_enteringRootFinset_iff.mp hl
  have hin : F.inCutSet (Sl : Set V) = ∅ := by
    dsimp only [Sl]; rw [coe_enteringTreeFinset]; exact F.inCutSet_enteringTreeVerts_eq_empty l
  have hFG := replaceOutArcs_mem_of_inCutSet hFD hF_ef hHD hH_ef hin
  have hFG_roots : (F.replaceOutArcs H (Sl : Set V)).enteringRootFinset =
      F.enteringRootFinset.erase l := by
    ext r
    simp only [mem_enteringRootFinset_iff, isSink_replaceOutArcs_iff, Finset.mem_coe,
      Finset.mem_erase]
    constructor
    · rintro (⟨hrS, hrH⟩ | ⟨hrS, hrF⟩)
      · exact (Finset.disjoint_left.mp hdj (mem_enteringRootFinset_iff.mpr hrH) hrS).elim
      · exact ⟨fun h ↦ hrS (h ▸ mem_enteringTreeFinset_iff.mpr .refl), hrF⟩
    · rintro ⟨hrl, hrF⟩
      have hrS : r ∉ Sl := fun hm ↦
        hrl (eq_of_isSink_of_mem_enteringTreeFinset hF_ef hl_sink hrF hm)
      exact Or.inr ⟨hrS, hrF⟩
  exact mem_enteringForestsK_iff.mpr ⟨hFG.1, hFG.2, by
    rw [hFG_roots, Finset.card_erase_of_mem hl, hF_card]⟩

private lemma replaceOutArcs_outCut_mem {D F H : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (hF : F ∈ enteringForestsK D k) (hH : H ∈ enteringForestsK D (k - 1))
    {l : V} (hl : l ∈ F.enteringRootFinset)
    (hdj : Disjoint H.enteringRootFinset (F.enteringTreeFinset l)) :
    let Sl := F.enteringTreeFinset l
    let HF := H.replaceOutArcs F (Sl : Set V)
    HF ∈ enteringForestsK D k ∧
      ∀ r : V, r ∈ HF.enteringRootFinset ↔ r = l ∨ r ∈ H.enteringRootFinset := by
  classical
  intro Sl HF
  rw [mem_enteringForestsK_iff] at hF hH
  obtain ⟨hFD, hF_ef, _⟩ := hF
  obtain ⟨hHD, hH_ef, hH_card⟩ := hH
  have hl_sink : F.IsSink l := mem_enteringRootFinset_iff.mp hl
  have hout : F.outCutSet (Sl : Set V) = ∅ := by
    dsimp only [Sl]; rw [coe_enteringTreeFinset]
    exact hF_ef.outCutSet_enteringTreeVerts_eq_empty hl_sink
  have hHF_ef : HF.IsEnteringForest := replaceOutArcs_of_outCutSet_eq_empty hF_ef hH_ef hout
  have hHF_le : HF ≤ D := fun u w huw ↦ by
    rcases (replaceOutArcs_adj H F (Sl : Set V) u w).mp huw with ⟨_, h⟩ | ⟨_, h⟩
    exacts [hFD h, hHD h]
  have hl_not_H : l ∉ H.enteringRootFinset :=
    Finset.disjoint_right.mp hdj (mem_enteringTreeFinset_iff.mpr .refl)
  have hHF_roots : HF.enteringRootFinset = insert l H.enteringRootFinset := by
    ext r
    simp only [mem_enteringRootFinset_iff, isSink_replaceOutArcs_iff, Finset.mem_coe,
      Finset.mem_insert, HF]
    constructor
    · rintro (⟨hrSl, hrF⟩ | ⟨_, hrH⟩)
      · exact Or.inl (eq_of_isSink_of_mem_enteringTreeFinset hF_ef hl_sink hrF hrSl)
      · exact Or.inr hrH
    · rintro (rfl | hrH)
      · exact Or.inl ⟨mem_enteringTreeFinset_iff.mpr .refl, hl_sink⟩
      · exact Or.inr ⟨Finset.disjoint_left.mp hdj (mem_enteringRootFinset_iff.mpr hrH), hrH⟩
  have hHF_card : HF.enteringRootFinset.card = k := by
    rw [hHF_roots, Finset.card_insert_of_notMem hl_not_H, hH_card]
    omega
  exact ⟨mem_enteringForestsK_iff.mpr ⟨hHF_le, hHF_ef, hHF_card⟩, fun r ↦ by
    rw [hHF_roots, Finset.mem_insert]⟩

private lemma pseudoDescendant_of_replaceOutArcs_outCut {D F G : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (hF : F ∈ enteringForestsK D k) (hG : G ∈ enteringForestsK D (k - 1))
    {l : V} (hl : l ∈ F.enteringRootFinset)
    (hdj : Disjoint G.enteringRootFinset (F.enteringTreeFinset l)) :
    IsPseudoDescendant D (G.replaceOutArcs F (F.enteringTreeFinset l : Set V)) G l := by
  classical
  let Sl := F.enteringTreeFinset l
  let F₁ := G.replaceOutArcs F (Sl : Set V)
  obtain ⟨hF₁_mem, hF₁_roots⟩ := replaceOutArcs_outCut_mem hk hF hG hl hdj
  rw [mem_enteringForestsK_iff] at hF hG hF₁_mem
  obtain ⟨hFD, hF_ef, _⟩ := hF
  obtain ⟨hGD, hG_ef, _⟩ := hG
  obtain ⟨hF₁_le, hF₁_ef, _⟩ := hF₁_mem
  have hl_sink : F.IsSink l := mem_enteringRootFinset_iff.mp hl
  have hl_not_G : l ∉ G.enteringRootFinset :=
    Finset.disjoint_right.mp hdj (mem_enteringTreeFinset_iff.mpr .refl)
  have hout : F.outCutSet (Sl : Set V) = ∅ := by
    dsimp only [Sl]; rw [coe_enteringTreeFinset]
    exact hF_ef.outCutSet_enteringTreeVerts_eq_empty hl_sink
  have hF₁_out : F₁.outCutSet (Sl : Set V) = ∅ := by
    ext w
    simp only [mem_outCutSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hwSl u huSl huw
    have huF : F.Adj u w :=
      ((replaceOutArcs_adj G F (Sl : Set V) u w).mp huw).elim (·.2) (fun h ↦ (h.1 huSl).elim)
    have hmem : w ∈ F.outCutSet (Sl : Set V) := ⟨hwSl, u, huSl, huF⟩
    rw [hout] at hmem
    exact hmem
  have hlF₁_sink : F₁.IsSink l :=
    mem_enteringRootFinset_iff.mp ((hF₁_roots l).mpr (Or.inl rfl))
  refine ⟨hF₁_le, hF₁_ef, hGD, hG_ef, hlF₁_sink, ?_, fun q hqG ↦ ?_⟩
  · ext x
    simp only [mem_enteringRoots_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    have hx' : x ∈ G.enteringRootFinset ↔ x ∈ F₁.enteringRootFinset ∧ x ≠ l := by
      rw [hF₁_roots x]
      exact ⟨fun h ↦ ⟨Or.inr h, fun heq ↦ hl_not_G (heq ▸ h)⟩,
        fun ⟨h1, hne⟩ ↦ h1.resolve_left hne⟩
    simpa only [mem_enteringRootFinset_iff] using hx'
  · have hq_not_Sl : q ∉ (Sl : Set V) :=
      Finset.disjoint_left.mp hdj (mem_enteringRootFinset_iff.mpr hqG)
    have h_avoid : Disjoint (F₁.enteringTreeVerts q) (Sl : Set V) := by
      rw [Set.disjoint_left]
      intro u huq huSl
      have hreach : ReflTransGen F₁.Adj u q := huq
      have hstay : ∀ {a b : V}, a ∈ (Sl : Set V) → ReflTransGen F₁.Adj a b → b ∈ (Sl : Set V) := by
        intro a b ha hab
        induction hab with
        | refl => exact ha
        | @tail c d _ hcd ih_w =>
          by_contra hd_not
          have hmem : d ∈ F₁.outCutSet (Sl : Set V) := ⟨hd_not, c, ih_w, hcd⟩
          rw [hF₁_out] at hmem
          exact hmem
      exact hq_not_Sl (hstay huSl hreach)
    ext u w
    simp only [Digraph.restrictVerts_adj]
    constructor
    · rintro ⟨huw, huq, hwq⟩
      have huSl : u ∉ (Sl : Set V) := Set.disjoint_left.mp h_avoid huq
      exact ⟨(replaceOutArcs_adj G F (Sl : Set V) u w).mpr (Or.inr ⟨huSl, huw⟩), huq, hwq⟩
    · rintro ⟨huw, huq, hwq⟩
      have huSl : u ∉ (Sl : Set V) := Set.disjoint_left.mp h_avoid huq
      have hGw : G.Adj u w :=
        ((replaceOutArcs_adj G F (Sl : Set V) u w).mp huw).elim
          (fun h ↦ (huSl h.1).elim) (·.2)
      exact ⟨hGw, huq, hwq⟩

end SharedHelpers

section RelatedForestsAndCriteria
variable {V : Type*} [Fintype V]

/-- Criterion for a pseudo-descendant `G ∈ \mathcal{P}^F_j` of a minimal forest
`F ∈ \tilde{\mathcal{F}}^k` to be minimal in $\tilde{\mathcal{F}}^{k-1}$:
$\Upsilon^G_{\mathcal{V}T^F_j} = \mu^\circ_{\mathcal{V}T^F_j}$ and
$\mu^\circ_{\mathcal{V}T^F_j} - \mu^\bullet_{\mathcal{V}T^F_j} = \min_{l \in \mathcal{K}_F}
(\mu^\circ_{\mathcal{V}T^F_l} - \mu^\bullet_{\mathcal{V}T^F_l})$. -/
theorem property5 {D F G : Digraph V} {v : V → V → ℝ} {k : ℕ}
    (hF : F ∈ minEnteringForestsK D v k) {j : V} (hj : j ∈ F.enteringRootFinset)
    (hP : IsPseudoDescendant D F G j) :
    G ∈ minEnteringForestsK D v (k - 1) ↔
      (arcWeightOn v G (F.enteringTreeFinset j) : WithTop ℝ) =
          muCirc D v (F.enteringTreeFinset j) ∧
        withTopSub (muCirc D v (F.enteringTreeFinset j))
            (muBullet D v (F.enteringTreeFinset j)) =
          F.enteringRootFinset.inf fun l ↦
            withTopSub (muCirc D v (F.enteringTreeFinset l))
              (muBullet D v (F.enteringTreeFinset l)) := by
  classical
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  have hF_min := (isMinEnteringForestK_iff_forall.mp hF).2
  have hk_pos : 1 ≤ k := by
    have hcard : F.enteringRootFinset.card = k := (mem_enteringForestsK_iff.mp hFk).2.2
    exact hcard ▸ Finset.card_pos.mpr ⟨j, hj⟩
  let Sj := F.enteringTreeFinset j
  have hG_mem : G ∈ enteringForestsK D (k - 1) := hP.mem_enteringForestsK hFk
  have hG_circ : G ∈ enteringForestsCirc D Sj := by
    rw [mem_enteringForestsCirc_iff_disjoint]
    exact ⟨hP.2.2.1, hP.2.2.2.1, hP.disjoint_enteringRootFinset⟩
  have hj_prop3 := property3 hF hj
  have hGw : arcWeight v G =
      arcWeight v F - arcWeightOn v F Sj + arcWeightOn v G Sj :=
    hP.arcWeight_eq_add_sub v
  have h_all_eq : ∀ {l : V}, l ∈ F.enteringRootFinset →
      muBullet D v (F.enteringTreeFinset l) =
        (arcWeightOn v F (F.enteringTreeFinset l) : WithTop ℝ) :=
    fun hl ↦ (property3 hF hl).2.1
  have h_lower_H : ∀ H ∈ enteringForestsK D (k - 1),
      (F.enteringRootFinset.inf fun l ↦
        withTopSub (muCirc D v (F.enteringTreeFinset l))
          (muBullet D v (F.enteringTreeFinset l))) ≤
        withTopSub (arcWeight v H : WithTop ℝ) (arcWeight v F : WithTop ℝ) := by
    intro H hH
    obtain ⟨l, hlF, hdj⟩ := exists_root_disjoint_enteringTreeFinset hk_pos hFk hH
    let Sl := F.enteringTreeFinset l
    have hH' := mem_enteringForestsK_iff.mp hH
    have hH_circ : H ∈ enteringForestsCirc D Sl :=
      mem_enteringForestsCirc_iff_disjoint.mpr ⟨hH'.1, hH'.2.1, hdj⟩
    obtain ⟨hHF_mem, _⟩ := replaceOutArcs_outCut_mem hk_pos hFk hH hlF hdj
    have hF_le_HF := hF_min (H.replaceOutArcs F (Sl : Set V)) hHF_mem
    rw [arcWeight_replaceOutArcs] at hF_le_HF
    have hineq : arcWeightOn v H Sl - arcWeightOn v F Sl ≤ arcWeight v H - arcWeight v F := by
      linarith
    have h_inf_le : (F.enteringRootFinset.inf fun m ↦
          withTopSub (muCirc D v (F.enteringTreeFinset m))
            (muBullet D v (F.enteringTreeFinset m))) ≤
        withTopSub (muCirc D v Sl) (muBullet D v Sl) := Finset.inf_le hlF
    have hmu_H : muCirc D v Sl ≤ (arcWeightOn v H Sl : WithTop ℝ) := Finset.inf_le hH_circ
    rw [h_all_eq hlF] at h_inf_le
    rw [withTopSub_coe_coe]
    have h1 := withTopSub_le_withTopSub_of_le (r := arcWeightOn v F Sl) hmu_H
    rw [withTopSub_coe_coe] at h1
    exact le_trans h_inf_le (le_trans h1 (WithTop.coe_le_coe.mpr hineq))
  constructor
  · intro hG
    have hG_min := (isMinEnteringForestK_iff_forall.mp hG).2
    have hG_eq_mu : (arcWeightOn v G Sj : WithTop ℝ) = muCirc D v Sj := by
      refine le_antisymm ?_ (Finset.inf_le hG_circ)
      refine Finset.le_inf fun H hH ↦ ?_
      have hFG_mem := replaceOutArcs_disjoint_mem hFk hj hH
      have hG_le_FG := hG_min (F.replaceOutArcs H (Sj : Set V)) hFG_mem
      rw [arcWeight_replaceOutArcs] at hG_le_FG
      exact WithTop.coe_le_coe.mpr (by linarith)
    refine ⟨hG_eq_mu, le_antisymm ?_ (Finset.inf_le hj)⟩
    refine Finset.le_inf fun l hl ↦ ?_
    by_cases hl_ne : (enteringForestsCirc D (F.enteringTreeFinset l)).Nonempty
    · obtain ⟨H, hH, hH_eq⟩ := Finset.exists_mem_eq_inf
        (enteringForestsCirc D (F.enteringTreeFinset l)) hl_ne
        (fun H ↦ (arcWeightOn v H (F.enteringTreeFinset l) : WithTop ℝ))
      have hFH_mem := replaceOutArcs_disjoint_mem hFk hl hH
      have hG_le_FH := hG_min (F.replaceOutArcs H (F.enteringTreeFinset l : Set V)) hFH_mem
      rw [arcWeight_replaceOutArcs] at hG_le_FH
      have hle_diff : arcWeightOn v G Sj - arcWeightOn v F Sj ≤
          arcWeightOn v H (F.enteringTreeFinset l) -
            arcWeightOn v F (F.enteringTreeFinset l) := by
        linarith
      rw [← hG_eq_mu, hj_prop3.2.1, h_all_eq hl, withTopSub_coe_coe]
      change _ ≤ withTopSub (muCirc D v (F.enteringTreeFinset l))
        (arcWeightOn v F (F.enteringTreeFinset l) : WithTop ℝ)
      rw [muCirc, hH_eq, withTopSub_coe_coe]
      exact WithTop.coe_le_coe.mpr hle_diff
    · rw [Finset.not_nonempty_iff_eq_empty] at hl_ne
      have htop : muCirc D v (F.enteringTreeFinset l) = ⊤ := by simp [muCirc, hl_ne]
      simp [htop]
  · rintro ⟨hG_eq, hmin_eq⟩
    rw [isMinEnteringForestK_iff_forall]
    refine ⟨hG_mem, fun H hH ↦ ?_⟩
    have hH_bound := h_lower_H H hH
    rw [← hmin_eq, ← hG_eq, hj_prop3.2.1, withTopSub_coe_coe, withTopSub_coe_coe,
      WithTop.coe_le_coe] at hH_bound
    linarith

/-- Criterion for a descendant `G ∈ \mathcal{R}^F_y` of a minimal forest
`F ∈ \tilde{\mathcal{F}}^k` to be minimal in $\tilde{\mathcal{F}}^{k-1}$:
$\Upsilon^G_{\mathcal{V}T^F_y} = \lambda^\circ_{\mathcal{V}T^F_y}$ and
$\lambda^\circ_{\mathcal{V}T^F_y} - \lambda^\bullet_{\mathcal{V}T^F_y} =
\min_{l \in \mathcal{K}_F} (\lambda^\circ_{\mathcal{V}T^F_l} -
\lambda^\bullet_{\mathcal{V}T^F_l})$. -/
theorem theorem2 {D F G : Digraph V} {v : V → V → ℝ} {k : ℕ}
    (hF : F ∈ minEnteringForestsK D v k) {y : V} (hy : y ∈ F.enteringRootFinset)
    (hR : IsDescendant D F G y) :
    G ∈ minEnteringForestsK D v (k - 1) ↔
      (arcWeightOn v G (F.enteringTreeFinset y) : WithTop ℝ) =
          lambdaCirc D v (F.enteringTreeFinset y) ∧
        withTopSub (lambdaCirc D v (F.enteringTreeFinset y))
            (lambdaBullet D v (F.enteringTreeFinset y)) =
          F.enteringRootFinset.inf fun l ↦
            withTopSub (lambdaCirc D v (F.enteringTreeFinset l))
              (lambdaBullet D v (F.enteringTreeFinset l)) := by
  have h5 := property5 hF hy hR.1
  have h_eq : ∀ l ∈ F.enteringRootFinset,
      muCirc D v (F.enteringTreeFinset l) = lambdaCirc D v (F.enteringTreeFinset l) ∧
      muBullet D v (F.enteringTreeFinset l) = lambdaBullet D v (F.enteringTreeFinset l) :=
    fun l hl ↦ ⟨theorem1 hF hl, (property3 hF hl).2.1.trans (property3 hF hl).2.2.1.symm⟩
  rw [h5, (h_eq y hy).1, (h_eq y hy).2]
  have hinf : (F.enteringRootFinset.inf fun l ↦
        withTopSub (muCirc D v (F.enteringTreeFinset l))
          (muBullet D v (F.enteringTreeFinset l))) =
      F.enteringRootFinset.inf fun l ↦
        withTopSub (lambdaCirc D v (F.enteringTreeFinset l))
          (lambdaBullet D v (F.enteringTreeFinset l)) :=
    Finset.inf_congr rfl fun l hl ↦ by rw [(h_eq l hl).1, (h_eq l hl).2]
  rw [hinf]

/-- Step weight increment formula: for any minimal forest $F \in \tilde{\mathcal{F}}^k$ with
$1 \le k$, $\phi^{k-1} - \phi^k = \min_{l \in \mathcal{K}_F}
(\lambda^\circ_{\mathcal{V}T^F_l} - \lambda^\bullet_{\mathcal{V}T^F_l})$. -/
theorem corollary1 {D F : Digraph V} {v : V → V → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hF : F ∈ minEnteringForestsK D v k) :
    withTopSub (phi D v (k - 1)) (phi D v k) =
      F.enteringRootFinset.inf fun l ↦
        withTopSub (lambdaCirc D v (F.enteringTreeFinset l))
          (lambdaBullet D v (F.enteringTreeFinset l)) := by
  classical
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  have hF_w : phi D v k = (arcWeight v F : WithTop ℝ) := (mem_minEnteringForestsK_iff.mp hF).2.symm
  have h_all_eq : ∀ l ∈ F.enteringRootFinset,
      muCirc D v (F.enteringTreeFinset l) = lambdaCirc D v (F.enteringTreeFinset l) ∧
      lambdaBullet D v (F.enteringTreeFinset l) =
        (arcWeightOn v F (F.enteringTreeFinset l) : WithTop ℝ) :=
    fun l hl ↦ ⟨theorem1 hF hl, (property3 hF hl).2.2.1⟩
  have h_circ_to_k_sub : ∀ l ∈ F.enteringRootFinset,
      withTopSub (phi D v (k - 1)) (phi D v k) ≤
        withTopSub (lambdaCirc D v (F.enteringTreeFinset l))
          (lambdaBullet D v (F.enteringTreeFinset l)) := by
    intro l hl
    rw [← (h_all_eq l hl).1, (h_all_eq l hl).2]
    by_cases hne : (enteringForestsCirc D (F.enteringTreeFinset l)).Nonempty
    · obtain ⟨H, hH, hH_eq⟩ := Finset.exists_mem_eq_inf
        (enteringForestsCirc D (F.enteringTreeFinset l)) hne
        (fun H ↦ (arcWeightOn v H (F.enteringTreeFinset l) : WithTop ℝ))
      have hFH_mem := replaceOutArcs_disjoint_mem hFk hl hH
      have hphi_le : phi D v (k - 1) ≤
          (arcWeight v (F.replaceOutArcs H (F.enteringTreeFinset l : Set V)) : WithTop ℝ) :=
        phi_le_arcWeight hFH_mem
      rw [arcWeight_replaceOutArcs] at hphi_le
      rw [hF_w]
      change _ ≤ withTopSub (muCirc D v (F.enteringTreeFinset l))
        (arcWeightOn v F (F.enteringTreeFinset l) : WithTop ℝ)
      rw [muCirc, hH_eq]
      have hsub_le := withTopSub_le_withTopSub_of_le (r := arcWeight v F) hphi_le
      rw [withTopSub_coe_coe] at hsub_le
      rw [withTopSub_coe_coe]
      have h_arith : arcWeight v F - arcWeightOn v F (F.enteringTreeFinset l) +
          arcWeightOn v H (F.enteringTreeFinset l) - arcWeight v F =
          arcWeightOn v H (F.enteringTreeFinset l) -
            arcWeightOn v F (F.enteringTreeFinset l) := by
        ring
      rwa [h_arith] at hsub_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have htop : muCirc D v (F.enteringTreeFinset l) = ⊤ := by simp [muCirc, hne]
      simp [htop]
  refine le_antisymm (Finset.le_inf h_circ_to_k_sub) ?_
  by_cases hne : (enteringForestsK D (k - 1)).Nonempty
  · obtain ⟨H, hH⟩ := exists_mem_minEnteringForestsK v hne
    have hH_w : phi D v (k - 1) = (arcWeight v H : WithTop ℝ) :=
      (mem_minEnteringForestsK_iff.mp hH).2.symm
    have hHk := (mem_minEnteringForestsK_iff.mp hH).1
    obtain ⟨l, hl, hdj⟩ := exists_root_disjoint_enteringTreeFinset hk hFk hHk
    let Sl := F.enteringTreeFinset l
    obtain ⟨hHF_mem, _⟩ := replaceOutArcs_outCut_mem hk hFk hHk hl hdj
    have hF_le_HF := (isMinEnteringForestK_iff_forall.mp hF).2
      (H.replaceOutArcs F (Sl : Set V)) hHF_mem
    rw [arcWeight_replaceOutArcs] at hF_le_HF
    have hHk' := mem_enteringForestsK_iff.mp hHk
    have hH_circ : H ∈ enteringForestsCirc D Sl :=
      mem_enteringForestsCirc_iff_disjoint.mpr ⟨hHk'.1, hHk'.2.1, hdj⟩
    have h_inf_le : (F.enteringRootFinset.inf fun m ↦
          withTopSub (lambdaCirc D v (F.enteringTreeFinset m))
            (lambdaBullet D v (F.enteringTreeFinset m))) ≤
        withTopSub (lambdaCirc D v Sl) (lambdaBullet D v Sl) := Finset.inf_le hl
    have hmu_le : muCirc D v Sl ≤ (arcWeightOn v H Sl : WithTop ℝ) := Finset.inf_le hH_circ
    rw [← (h_all_eq l hl).1, (h_all_eq l hl).2] at h_inf_le
    rw [hH_w, hF_w, withTopSub_coe_coe]
    have h1 := withTopSub_le_withTopSub_of_le (r := arcWeightOn v F Sl) hmu_le
    rw [withTopSub_coe_coe] at h1
    have hineq : arcWeightOn v H Sl - arcWeightOn v F Sl ≤ arcWeight v H - arcWeight v F := by
      linarith
    exact le_trans h_inf_le (le_trans h1 (WithTop.coe_le_coe.mpr hineq))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hphi_top : phi D v (k - 1) = ⊤ := by simp [phi_def, hne]
    simp [hphi_top]

/-- Forward existence of a minimal descendant: if $\mathcal{F}^{k-1} \neq \emptyset$ and
$1 \le k$, every minimal $k$-tree forest $F \in \tilde{\mathcal{F}}^k$ has a descendant
$G \in \tilde{\mathcal{F}}^{k-1} \cap \mathcal{R}^F$. -/
theorem property4_forward {D F : Digraph V} {v : V → V → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hne : (enteringForestsK D (k - 1)).Nonempty) (hF : F ∈ minEnteringForestsK D v k) :
    ∃ G ∈ minEnteringForestsK D v (k - 1), IsAnyDescendant D F G := by
  classical
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  rw [mem_enteringForestsK_iff] at hFk
  obtain ⟨hFD, hF_ef, hF_card⟩ := hFk
  have hroot_ne : F.enteringRootFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy, hy_min⟩ := Finset.exists_mem_eq_inf F.enteringRootFinset hroot_ne
    (fun l ↦ withTopSub (lambdaCirc D v (F.enteringTreeFinset l))
      (lambdaBullet D v (F.enteringTreeFinset l)))
  have hcor := corollary1 hk hF
  rw [hy_min] at hcor
  have hphi_ne_top : phi D v (k - 1) ≠ ⊤ := by
    obtain ⟨H, hH⟩ := exists_mem_minEnteringForestsK v hne
    rw [← (mem_minEnteringForestsK_iff.mp hH).2]
    exact WithTop.coe_ne_top
  have hF_w : phi D v k = (arcWeight v F : WithTop ℝ) := (mem_minEnteringForestsK_iff.mp hF).2.symm
  have hy_ne_top : lambdaCirc D v (F.enteringTreeFinset y) ≠ ⊤ := by
    intro htop
    rw [htop, withTopSub_top_left, hF_w, withTopSub_coe] at hcor
    have hbot_eq : phi D v (k - 1) + ((-arcWeight v F : ℝ) : WithTop ℝ) = ⊤ := hcor
    cases hphi : phi D v (k - 1) with
    | top => exact hphi_ne_top hphi
    | coe r => simp [hphi] at hbot_eq
  let Sy := F.enteringTreeFinset y
  have hex_trees_ne : (exitingTreesOnUnion D Sy).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hy_ne_top (by simp [lambdaCirc, Sy, hemp])
  obtain ⟨T, hT_mem, hT_eq⟩ := Finset.exists_mem_eq_inf (exitingTreesOnUnion D Sy) hex_trees_ne
    (fun T ↦ (arcWeight v T : WithTop ℝ))
  have hT_lam : (arcWeight v T : WithTop ℝ) = lambdaCirc D v Sy := hT_eq.symm
  rw [mem_exitingTreesOnUnion_iff] at hT_mem
  obtain ⟨q, _, hTq_ex⟩ := hT_mem
  obtain ⟨r, hrSy, hTr, hT_res⟩ := hTq_ex
  have hy_sink : F.IsSink y := mem_enteringRootFinset_iff.mp hy
  have hin : F.inCutSet (Sy : Set V) = ∅ := by
    dsimp only [Sy]; rw [coe_enteringTreeFinset]; exact F.inCutSet_enteringTreeVerts_eq_empty y
  let G := F.replaceOutArcs T (Sy : Set V)
  have hG := replaceOutArcs_mem_of_inCutSet hFD hF_ef hTr.le hTr.isEnteringForest hin
  have hG_roots : G.enteringRootFinset = F.enteringRootFinset.erase y := by
    ext x
    simp only [mem_enteringRootFinset_iff, isSink_replaceOutArcs_iff, Finset.mem_coe,
      Finset.mem_erase, G]
    constructor
    · rintro (⟨hxS, hxT⟩ | ⟨hxS, hxF⟩)
      · have hxr : ReflTransGen T.Adj x r := hTr.reaches (Or.inr (Finset.mem_coe.mpr hxS))
        have heq : x = r := (hxT.eq_of_reflTransGen hxr).symm
        exact (hrSy (heq ▸ hxS)).elim
      · exact ⟨fun h ↦ hxS (h ▸ mem_enteringTreeFinset_iff.mpr .refl), hxF⟩
    · rintro ⟨hxy, hxF⟩
      exact Or.inr ⟨fun hm ↦ hxy (eq_of_isSink_of_mem_enteringTreeFinset hF_ef hy_sink hxF hm), hxF⟩
  have hG_pseudo : IsPseudoDescendant D F G y := by
    refine ⟨hFD, hF_ef, hG.1, hG.2, hy_sink, ?_, fun q' hq' ↦ ?_⟩
    · ext x
      have hx' : x ∈ G.enteringRootFinset ↔ x ∈ F.enteringRootFinset.erase y := by
        rw [hG_roots]
      simpa [mem_enteringRootFinset_iff, mem_enteringRoots_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, and_comm] using hx'
    · ext u w
      simp only [Digraph.restrictVerts_adj]
      have hq'F : F.IsSink q' := by
        have h1 : q' ∈ G.enteringRootFinset := mem_enteringRootFinset_iff.mpr hq'
        rw [hG_roots, Finset.mem_erase] at h1
        exact mem_enteringRootFinset_iff.mp h1.2
      have hq'ne : q' ≠ y := by
        have h1 : q' ∈ G.enteringRootFinset := mem_enteringRootFinset_iff.mpr hq'
        rw [hG_roots, Finset.mem_erase] at h1
        exact h1.1
      have hdj : Disjoint (F.enteringTreeVerts q') (Sy : Set V) := by
        dsimp only [Sy]; rw [coe_enteringTreeFinset]
        exact hF_ef.disjoint_enteringTreeVerts hq'F hy_sink hq'ne
      constructor
      · rintro ⟨huw, huq, hwq⟩
        have huS : u ∉ (Sy : Set V) := Set.disjoint_left.mp hdj huq
        have hFw : F.Adj u w :=
          ((replaceOutArcs_adj F T (Sy : Set V) u w).mp huw).elim
            (fun h ↦ (huS h.1).elim) (·.2)
        exact ⟨hFw, huq, hwq⟩
      · rintro ⟨huw, huq, hwq⟩
        have huS : u ∉ (Sy : Set V) := Set.disjoint_left.mp hdj huq
        exact ⟨(replaceOutArcs_adj F T (Sy : Set V) u w).mpr (Or.inr ⟨huS, huw⟩), huq, hwq⟩
  have hG_tree : (G.induce (F.enteringTreeVerts y)).IsEnteringTree := by
    have hq_mem : q ∈ F.enteringTreeVerts y := by
      rw [← coe_enteringTreeFinset]; exact Finset.mem_coe.mpr hT_res.root_mem
    have h_ind_at : (G.induce (F.enteringTreeVerts y)).IsEnteringTreeAt ⟨q, hq_mem⟩ := by
      refine ⟨hG.2.induce _, fun ⟨w, hw⟩ hqw ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hGw : G.Adj q w := Digraph.induce_adj.mp hqw
        have hqS : q ∈ (Sy : Set V) := Finset.mem_coe.mpr hT_res.root_mem
        have hwS : w ∈ (Sy : Set V) := by
          dsimp only [Sy]; rw [coe_enteringTreeFinset]; exact hw
        have hTw : T.Adj q w :=
          ((replaceOutArcs_adj F T (Sy : Set V) q w).mp hGw).elim (·.2) (fun h ↦ (h.1 hqS).elim)
        exact hT_res.isSink w ⟨hTw, hqS, hwS⟩
      · have hxS : x ∈ (Sy : Set V) := by
          dsimp only [Sy]; rw [coe_enteringTreeFinset]; exact hx
        have hreach : ReflTransGen (T.restrictVerts (Sy : Set V)).Adj x q := hT_res.reaches hxS
        have hlift : ∀ {a b : V}, ReflTransGen (T.restrictVerts (Sy : Set V)).Adj a b →
            (ha : a ∈ F.enteringTreeVerts y) → (hb : b ∈ F.enteringTreeVerts y) →
            ReflTransGen (G.induce (F.enteringTreeVerts y)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b hab
          induction hab with
          | refl => intro ha hb; cases Subsingleton.elim ha hb; exact .refl
          | @tail c d _ hcd ih =>
            intro ha hd
            have hcS : c ∈ (Sy : Set V) := (hT_res.supportedOn hcd).1
            have hc : c ∈ F.enteringTreeVerts y :=
              mem_enteringTreeVerts_of_finset (Finset.mem_coe.mp hcS)
            have hcG : G.Adj c d :=
              (replaceOutArcs_adj F T (Sy : Set V) c d).mpr (Or.inl ⟨hcS, hcd.1⟩)
            exact (ih ha hc).tail (Digraph.induce_adj.mpr hcG)
        exact hlift hreach hx hq_mem
    exact h_ind_at.isEnteringTree
  have hG_desc : IsDescendant D F G y := ⟨hG_pseudo, hG_tree⟩
  have hG_w : arcWeightOn v G Sy = arcWeight v T := by
    have hT_supp : T.SupportedOn (insert r (Sy : Set V)) := hTr.supportedOn
    have hcompl : arcWeightOn v T (Finset.univ \ Sy) = 0 := by
      simp only [arcWeightOn_def]
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hiS : i ∉ Sy := (Finset.mem_sdiff.mp hi).2
      refine ite_eq_right fun hij : T.Adj i j ↦ ?_
      rcases Set.mem_insert_iff.mp (hT_supp hij).1 with rfl | hi_in
      · exact (hTr.isSink j hij).elim
      · exact (hiS (Finset.mem_coe.mp hi_in)).elim
    have h1 := arcWeightOn_add_compl v T Sy
    have hG_eq : arcWeightOn v G Sy = arcWeightOn v T Sy :=
      arcWeightOn_replaceOutArcs_of_subset v F T Sy Sy Subset.rfl
    linarith
  have hG_min : G ∈ minEnteringForestsK D v (k - 1) := by
    rw [theorem2 hF hy hG_desc]
    refine ⟨?_, hy_min.symm⟩
    rw [hG_w, hT_lam]
  exact ⟨G, hG_min, y, hy_sink, hG_desc⟩

private lemma exists_enteringForestK_succ_of_le_card {D G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hkN : k ≤ Fintype.card V) (hG : G ∈ enteringForestsK D (k - 1)) :
    (enteringForestsK D k).Nonempty := by
  classical
  rw [mem_enteringForestsK_iff] at hG
  obtain ⟨hGD, hG_ef, hG_card⟩ := hG
  have harc := hG_ef.arcCount_add_card_enteringRootFinset
  have harc_pos : 0 < G.arcCount := by omega
  rw [arcCount_eq_card_filter, Finset.card_pos] at harc_pos
  obtain ⟨⟨a, b⟩, hab⟩ := harc_pos
  have hab_adj : G.Adj a b := (Finset.mem_filter.mp hab).2
  let F := G.deleteArc a b
  have hFD : F ≤ D := le_trans (G.deleteArc_le a b) hGD
  have hF_ef : F.IsEnteringForest := hG_ef.anti (G.deleteArc_le a b)
  have hF_roots : F.enteringRootFinset = insert a G.enteringRootFinset := by
    ext r
    simp only [mem_enteringRootFinset_iff, isSink_iff, deleteArc_adj, Finset.mem_insert, F]
    constructor
    · intro hr
      by_cases hra : r = a
      · exact Or.inl hra
      · exact Or.inr fun w h ↦ hr w ⟨h, fun h' ↦ hra h'.1⟩
    · rintro (rfl | hr) w ⟨h1, h2⟩
      · exact h2 ⟨rfl, hG_ef.eq_of_adj_left h1 hab_adj⟩
      · exact hr w h1
  have ha_not : a ∉ G.enteringRootFinset := fun hm ↦
    (mem_enteringRootFinset_iff.mp hm) b hab_adj
  have hF_card : F.enteringRootFinset.card = k := by
    rw [hF_roots, Finset.card_insert_of_notMem ha_not, hG_card]
    omega
  exact ⟨F, mem_enteringForestsK_iff.mpr ⟨hFD, hF_ef, hF_card⟩⟩

omit [Fintype V] in
private lemma reflTransGen_restrictVerts_to_digraph {G : Digraph V} {S : Set V} {x a : V}
    (h : ReflTransGen (G.restrictVerts S).Adj x a) : ReflTransGen G.Adj x a := by
  induction h with
  | refl => exact .refl
  | tail _ hcd ih => exact ih.tail hcd.1

private lemma pseudoDescendant_to_descendant_aux {D G : Digraph V} {v : V → V → ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hG : G ∈ minEnteringForestsK D v (k - 1)) (l : V) :
    ∀ n : ℕ, ∀ F ∈ minEnteringForestsK D v k, IsPseudoDescendant D F G l →
      (F.enteringTreeFinset l).card = n →
      ∃ F' ∈ minEnteringForestsK D v k, IsDescendant D F' G l := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hF hP hn
    have hFk := (mem_minEnteringForestsK_iff.mp hF).1
    have hGk := (mem_minEnteringForestsK_iff.mp hG).1
    rw [mem_enteringForestsK_iff] at hFk hGk
    obtain ⟨hFD, hF_ef, hF_card⟩ := hFk
    obtain ⟨hGD, hG_ef, hG_card⟩ := hGk
    let S := F.enteringTreeFinset l
    have hlF : F.IsSink l := hP.2.2.2.2.1
    have hlS : l ∈ S := mem_enteringTreeFinset_iff.mpr .refl
    have hG_inCut_S : G.inCutSet (S : Set V) = ∅ := by
      ext u
      simp only [mem_inCutSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro huS w hwS huw
      have hu_not : u ∉ F.enteringTreeVerts l := by simpa [S] using huS
      have hFw : F.Adj u w := (hP.adj_iff_of_notMem_enteringTreeVerts hu_not).mp huw
      exact hu_not (.head hFw (mem_enteringTreeFinset_iff.mp hwS))
    let GS := G.restrictVerts (S : Set V)
    have hGS_ef : GS.IsEnteringForest := hG_ef.restrictVerts (S : Set V)
    obtain ⟨a, ⟨ha_sink, hla⟩, _⟩ := hGS_ef.existsUnique_root_reflTransGen l
    have haS : a ∈ S := by
      rcases Relation.ReflTransGen.cases_tail hla with rfl | ⟨c, _, hca⟩
      · exact hlS
      · exact Finset.mem_coe.mp hca.2.2
    have ha_nonsink_G : ¬ G.IsSink a := by
      intro hsink
      have hmem : a ∈ G.enteringRootFinset := mem_enteringRootFinset_iff.mpr hsink
      exact Finset.disjoint_left.mp hP.disjoint_enteringRootFinset hmem haS
    rw [isSink_iff] at ha_nonsink_G; push Not at ha_nonsink_G
    obtain ⟨b, hab⟩ := ha_nonsink_G
    have hbS : b ∉ S := fun hb ↦ ha_sink b ⟨hab, haS, hb⟩
    let rG := G.enteringRoot hG_ef b
    have hrG_spec := G.enteringRoot_spec hG_ef b
    let D_set : Set V := GS.enteringTreeVerts a
    let D' : Finset V := GS.enteringTreeFinset a
    have hD'_coe : (D' : Set V) = D_set := coe_enteringTreeFinset GS a
    have hlD : l ∈ D_set := hla
    have hDS : D_set ⊆ (S : Set V) := by
      intro x hx
      rcases Relation.ReflTransGen.cases_head (mem_enteringTreeVerts_iff.mp hx) with
        rfl | ⟨c, hxc, _⟩
      · exact Finset.mem_coe.mpr haS
      · exact hxc.2.1
    have hDG : D_set ⊆ G.enteringTreeVerts rG := fun x hx ↦
      ((reflTransGen_restrictVerts_to_digraph (mem_enteringTreeVerts_iff.mp hx)).tail hab).trans
        hrG_spec.2
    have hDF : D_set ⊆ F.enteringTreeVerts l ∩ G.enteringTreeVerts rG := fun x hx ↦
      ⟨mem_enteringTreeVerts_of_finset (Finset.mem_coe.mp (hDS hx)), hDG hx⟩
    have hG_inCut_D : G.inCutSet D_set = ∅ := by
      ext u
      simp only [mem_inCutSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro huD w hwD huw
      by_cases huS : u ∈ (S : Set V)
      · exact huD (ReflTransGen.head ⟨huw, huS, hDS hwD⟩ hwD)
      · have hmem : u ∈ G.inCutSet (S : Set V) := ⟨huS, w, hDS hwD, huw⟩
        rw [hG_inCut_S] at hmem
        exact hmem
    have hG_outCut_D : G.outCutSet D_set ⊆ G.enteringTreeVerts rG \ F.enteringTreeVerts l := by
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
      refine ⟨hrG_spec.2, ?_⟩
      simpa [S] using hbS
    obtain ⟨hQ_pair, hR_pair⟩ := replaceOutArcs_pair_of_cut hFD hF_ef hGD hG_ef hDF
      hG_inCut_D hG_outCut_D
    let Q := F.replaceOutArcs G D_set
    let R := G.replaceOutArcs F D_set
    have hQ_roots : Q.enteringRootFinset = G.enteringRootFinset := by
      ext x
      simp only [mem_enteringRootFinset_iff, isSink_replaceOutArcs_iff, Q]
      constructor
      · rintro (⟨_, hxG⟩ | ⟨hxD, hxF⟩)
        · exact hxG
        · have hx_not_l : x ≠ l := fun h ↦ hxD (h ▸ hlD)
          have hxG : x ∈ G.enteringRoots := by
            rw [hP.2.2.2.2.2.1]; exact ⟨hxF, hx_not_l⟩
          exact hxG
      · intro hxG
        have hxS : x ∉ S := Finset.disjoint_left.mp hP.disjoint_enteringRootFinset
          (mem_enteringRootFinset_iff.mpr hxG)
        have hxD : x ∉ D_set := fun hm ↦ hxS (Finset.mem_coe.mp (hDS hm))
        have hxF : F.IsSink x := by
          have hx_in : x ∈ G.enteringRoots := hxG
          rw [hP.2.2.2.2.2.1] at hx_in
          exact hx_in.1
        exact Or.inr ⟨hxD, hxF⟩
    have hR_roots : R.enteringRootFinset = insert l G.enteringRootFinset := by
      ext x
      simp only [mem_enteringRootFinset_iff, isSink_replaceOutArcs_iff, Finset.mem_insert, R]
      constructor
      · rintro (⟨hxD, hxF⟩ | ⟨_, hxG⟩)
        · exact Or.inl (eq_of_isSink_of_mem_enteringTreeFinset hF_ef hlF hxF
            (Finset.mem_coe.mp (hDS hxD)))
        · exact Or.inr hxG
      · rintro (rfl | hxG)
        · exact Or.inl ⟨hlD, hlF⟩
        · have hxS : x ∉ S := Finset.disjoint_left.mp hP.disjoint_enteringRootFinset
            (mem_enteringRootFinset_iff.mpr hxG)
          exact Or.inr ⟨fun hm ↦ hxS (Finset.mem_coe.mp (hDS hm)), hxG⟩
    have hl_not_G : l ∉ G.enteringRootFinset :=
      Finset.disjoint_right.mp hP.disjoint_enteringRootFinset hlS
    have hQ_mem : Q ∈ enteringForestsK D (k - 1) :=
      mem_enteringForestsK_iff.mpr ⟨hQ_pair.1, hQ_pair.2, hQ_roots ▸ hG_card⟩
    have hR_mem : R ∈ enteringForestsK D k :=
      mem_enteringForestsK_iff.mpr ⟨hR_pair.1, hR_pair.2, by
        rw [hR_roots, Finset.card_insert_of_notMem hl_not_G, hG_card]; omega⟩
    have hQR_w : arcWeight v Q + arcWeight v R = arcWeight v F + arcWeight v G := by
      have h1 := arcWeight_replaceOutArcs v F G D'
      have h2 := arcWeight_replaceOutArcs v G F D'
      rw [hD'_coe] at h1 h2
      linarith
    have hF_le_R := (isMinEnteringForestK_iff_forall.mp hF).2 R hR_mem
    have hG_le_Q := (isMinEnteringForestK_iff_forall.mp hG).2 Q hQ_mem
    have hR_min : R ∈ minEnteringForestsK D v k :=
      isMinEnteringForestK_iff_forall.mpr ⟨hR_mem, fun H hH ↦ by
        have hFH := (isMinEnteringForestK_iff_forall.mp hF).2 H hH
        linarith⟩
    let S' := R.enteringTreeFinset l
    have hS'_sub_D : (S' : Set V) ⊆ D_set := by
      intro x hx
      have hxR : ReflTransGen R.Adj x l := mem_enteringTreeFinset_iff.mp hx
      clear hx
      have hR_in : ∀ {u w : V}, w ∈ D_set → R.Adj u w → u ∈ D_set := by
        intro u w hw huw
        by_contra huD
        have hGw : G.Adj u w :=
          ((replaceOutArcs_adj G F D_set u w).mp huw).elim (fun h ↦ (huD h.1).elim) (·.2)
        have hmem : u ∈ G.inCutSet D_set := ⟨huD, w, hw, hGw⟩
        rw [hG_inCut_D] at hmem
        exact hmem
      induction hxR using Relation.ReflTransGen.head_induction_on with
      | refl => exact hlD
      | @head c d hcd _ ih_d => exact hR_in ih_d hcd
    have hlR_mem : l ∈ R.enteringRootFinset := hR_roots ▸ Finset.mem_insert_self l _
    have hS'_disj_G : Disjoint G.enteringRootFinset S' := by
      rw [Finset.disjoint_left]
      intro r hrG hrS'
      have hrD : r ∈ D_set := hS'_sub_D (Finset.mem_coe.mpr hrS')
      exact Finset.disjoint_left.mp hP.disjoint_enteringRootFinset hrG
        (Finset.mem_coe.mp (hDS hrD))
    have hk1 : 1 ≤ k := by omega
    have hGk_mem : G ∈ enteringForestsK D (k - 1) :=
      mem_enteringForestsK_iff.mpr ⟨hGD, hG_ef, hG_card⟩
    obtain ⟨hF₂_mem, _⟩ := replaceOutArcs_outCut_mem hk1 hR_mem hGk_mem hlR_mem hS'_disj_G
    let F₂ := G.replaceOutArcs R (S' : Set V)
    have hG₂_circ : G ∈ enteringForestsCirc D S' :=
      mem_enteringForestsCirc_iff_disjoint.mpr ⟨hGD, hG_ef, hS'_disj_G⟩
    have hG₂_mem := replaceOutArcs_disjoint_mem hR_mem hlR_mem hG₂_circ
    have hF₂G₂_w : arcWeight v F₂ + arcWeight v (R.replaceOutArcs G (S' : Set V)) =
        arcWeight v R + arcWeight v G := by
      have h1 := arcWeight_replaceOutArcs v G R S'
      have h2 := arcWeight_replaceOutArcs v R G S'
      linarith
    have hR_le_F₂ := (isMinEnteringForestK_iff_forall.mp hR_min).2 F₂ hF₂_mem
    have hG_le_G₂ := (isMinEnteringForestK_iff_forall.mp hG).2
      (R.replaceOutArcs G (S' : Set V)) hG₂_mem
    have hF₂_min : F₂ ∈ minEnteringForestsK D v k :=
      isMinEnteringForestK_iff_forall.mpr ⟨hF₂_mem, fun H hH ↦ by
        have hRH := (isMinEnteringForestK_iff_forall.mp hR_min).2 H hH
        linarith⟩
    have hF₂_pseudo : IsPseudoDescendant D F₂ G l :=
      pseudoDescendant_of_replaceOutArcs_outCut hk1 hR_mem hGk_mem hlR_mem hS'_disj_G
    have hF₂_sub_D : (F₂.enteringTreeFinset l : Set V) ⊆ D_set := by
      intro x hx
      have hxF₂ : ReflTransGen F₂.Adj x l := mem_enteringTreeFinset_iff.mp (Finset.mem_coe.mp hx)
      clear hx
      have hF₂_in : ∀ {u w : V}, w ∈ D_set → F₂.Adj u w → u ∈ D_set := by
        intro u w hw huw
        by_contra huD
        have huS' : u ∉ (S' : Set V) := fun hm ↦ huD (hS'_sub_D hm)
        have hGw : G.Adj u w :=
          ((replaceOutArcs_adj G R (S' : Set V) u w).mp huw).elim
            (fun h ↦ (huS' h.1).elim) (·.2)
        have hmem : u ∈ G.inCutSet D_set := ⟨huD, w, hw, hGw⟩
        rw [hG_inCut_D] at hmem
        exact hmem
      induction hxF₂ using Relation.ReflTransGen.head_induction_on with
      | refl => exact hlD
      | @head c d hcd _ ih_d => exact hF₂_in ih_d hcd
    by_cases hfull : (F₂.enteringTreeFinset l : Set V) = D_set
    · have htree_D : (G.induce D_set).IsEnteringTree := by
        have hbase := hGS_ef.isEnteringTreeOn_enteringTreeVerts ha_sink
        have hind := hbase.induce_isEnteringTreeAt.isEnteringTree
        have heq_ind : (GS.restrictVerts D_set).induce D_set = G.induce D_set := by
          ext ⟨u, hu⟩ ⟨w, hw⟩
          simp only [Digraph.induce_adj, Digraph.restrictVerts_adj, GS]
          exact ⟨(·.1.1), fun h ↦ ⟨⟨h, hDS hu, hDS hw⟩, hu, hw⟩⟩
        change ((GS.restrictVerts D_set).induce D_set).IsEnteringTree at hind
        rwa [heq_ind] at hind
      have hfull' : F₂.enteringTreeVerts l = D_set := by
        rw [← coe_enteringTreeFinset F₂ l, hfull]
      have hdesc : IsDescendant D F₂ G l := ⟨hF₂_pseudo, hfull'.symm ▸ htree_D⟩
      exact ⟨F₂, hF₂_min, hdesc⟩
    · have hssub_D' : F₂.enteringTreeFinset l ⊂ D' := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          exact Finset.mem_coe.mp (hD'_coe ▸ hF₂_sub_D (Finset.mem_coe.mpr hx))
        · intro heq
          apply hfull
          rw [← hD'_coe, heq]
      have hle_D' : D'.card ≤ S.card := Finset.card_le_card fun x hx ↦
        Finset.mem_coe.mp (hDS (hD'_coe ▸ Finset.mem_coe.mpr hx))
      have hlt_S : (F₂.enteringTreeFinset l).card < S.card :=
        lt_of_lt_of_le (Finset.card_lt_card hssub_D') hle_D'
      exact ih (F₂.enteringTreeFinset l).card (hn ▸ hlt_S)
        F₂ hF₂_min hF₂_pseudo rfl

/-- Backward existence of a minimal ancestor: for $1 \le k \le N$, every minimal $(k-1)$-tree
forest $G \in \tilde{\mathcal{F}}^{k-1}$ has a minimal ancestor $F \in \tilde{\mathcal{F}}^k$
with $G \in \mathcal{R}^F$. -/
theorem property4_backward {D G : Digraph V} {v : V → V → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hkN : k ≤ Fintype.card V) (hG : G ∈ minEnteringForestsK D v (k - 1)) :
    ∃ F ∈ minEnteringForestsK D v k, IsAnyDescendant D F G := by
  classical
  rcases Nat.eq_or_lt_of_le hk with rfl | hk1lt
  · have : Nonempty V := Fintype.card_pos_iff.mp hkN
    exfalso
    have hGk := (mem_minEnteringForestsK_iff.mp hG).1
    obtain ⟨r, hr, _⟩ := (mem_enteringForestsK_iff.mp hGk).2.1.existsUnique_root_reflTransGen
      (Classical.arbitrary V)
    have hpos : 0 < G.enteringRootFinset.card :=
      Finset.card_pos.mpr ⟨r, mem_enteringRootFinset_iff.mpr hr.1⟩
    have h0 : G.enteringRootFinset.card = 0 := (mem_enteringForestsK_iff.mp hGk).2.2
    omega
  · have hk2 : 2 ≤ k := hk1lt
    have hGk := (mem_minEnteringForestsK_iff.mp hG).1
    have hne : (enteringForestsK D k).Nonempty := exists_enteringForestK_succ_of_le_card hk2 hkN hGk
    obtain ⟨F₀, hF₀⟩ := exists_mem_minEnteringForestsK v hne
    have hF₀k := (mem_minEnteringForestsK_iff.mp hF₀).1
    obtain ⟨l, hlF₀, hdj⟩ := exists_root_disjoint_enteringTreeFinset hk hF₀k hGk
    let S₀ := F₀.enteringTreeFinset l
    let F₁ := G.replaceOutArcs F₀ (S₀ : Set V)
    obtain ⟨hF₁_mem, _⟩ := replaceOutArcs_outCut_mem hk hF₀k hGk hlF₀ hdj
    have hGk' := mem_enteringForestsK_iff.mp hGk
    have hG_circ : G ∈ enteringForestsCirc D S₀ :=
      mem_enteringForestsCirc_iff_disjoint.mpr ⟨hGk'.1, hGk'.2.1, hdj⟩
    have hG₁_mem := replaceOutArcs_disjoint_mem hF₀k hlF₀ hG_circ
    have hFG₁_w : arcWeight v F₁ + arcWeight v (F₀.replaceOutArcs G (S₀ : Set V)) =
        arcWeight v F₀ + arcWeight v G := by
      have h1 := arcWeight_replaceOutArcs v G F₀ S₀
      have h2 := arcWeight_replaceOutArcs v F₀ G S₀
      linarith
    have hF₀_le_F₁ := (isMinEnteringForestK_iff_forall.mp hF₀).2 F₁ hF₁_mem
    have hG_le_G₁ := (isMinEnteringForestK_iff_forall.mp hG).2
      (F₀.replaceOutArcs G (S₀ : Set V)) hG₁_mem
    have hF₁_min : F₁ ∈ minEnteringForestsK D v k :=
      isMinEnteringForestK_iff_forall.mpr ⟨hF₁_mem, fun H hH ↦ by
        have hF₀H := (isMinEnteringForestK_iff_forall.mp hF₀).2 H hH
        linarith⟩
    have hF₁_pseudo : IsPseudoDescendant D F₁ G l :=
      pseudoDescendant_of_replaceOutArcs_outCut hk hF₀k hGk hlF₀ hdj
    obtain ⟨Fstar, hFstar_min, hFstar_desc⟩ :=
      pseudoDescendant_to_descendant_aux hk2 hG l (F₁.enteringTreeFinset l).card F₁ hF₁_min
        hF₁_pseudo rfl
    exact ⟨Fstar, hFstar_min, l, hFstar_desc.1.2.2.2.2.1, hFstar_desc⟩

/-- Weight recalculation upon merging trees: if `F ∈ \tilde{\mathcal{F}}^k`,
`y ∈ \mathcal{K}_F`, `G ∈ \tilde{\mathcal{F}}^{k-1} ∩ \mathcal{R}^F_y`, and the arc `(a, b)`
leaving $\mathcal{V}T^F_y$ in `G` enters $\mathcal{V}T^F_x$, then
$\mathcal{V}T^G_x = \mathcal{V}T^F_x \cup \mathcal{V}T^F_y$ and
$\lambda^\bullet_{\mathcal{V}T^G_x} = \lambda^\bullet_{\mathcal{V}T^F_x} +
\lambda^\circ_{\mathcal{V}T^F_y}$. -/
theorem proposition2 {D F G : Digraph V} {v : V → V → ℝ} {k : ℕ}
    (hF : F ∈ minEnteringForestsK D v k) {y : V} (hy : y ∈ F.enteringRootFinset)
    (hG : G ∈ minEnteringForestsK D v (k - 1)) (hDesc : IsDescendant D F G y)
    {a b x : V} (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hab : G.Adj a b) (hx : x ∈ F.enteringRootFinset) (hbx : b ∈ F.enteringTreeFinset x) :
    x ∈ G.enteringRootFinset ∧
      (∀ z : V, z ∈ G.enteringTreeFinset x ↔
        z ∈ F.enteringTreeFinset x ∨ z ∈ F.enteringTreeFinset y) ∧
      lambdaBullet D v (G.enteringTreeFinset x) =
        lambdaBullet D v (F.enteringTreeFinset x) + lambdaCirc D v (F.enteringTreeFinset y) := by
  classical
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  have hGk := (mem_minEnteringForestsK_iff.mp hG).1
  rw [mem_enteringForestsK_iff] at hFk hGk
  obtain ⟨_, hF_ef, _⟩ := hFk
  obtain ⟨_, hG_ef, _⟩ := hGk
  have hxy : x ≠ y := fun h ↦ hb (h ▸ hbx)
  have hxF_sink : F.IsSink x := mem_enteringRootFinset_iff.mp hx
  have hxG : x ∈ G.enteringRootFinset := by
    rw [mem_enteringRootFinset_iff, ← mem_enteringRoots_iff, hDesc.1.2.2.2.2.2.1]
    exact ⟨hxF_sink, hxy⟩
  have h_all_reach_a : ∀ z ∈ F.enteringTreeFinset y, ReflTransGen G.Adj z a := by
    obtain ⟨q, hq_spec, _⟩ := hDesc.2.existsUnique_sink
    have ha_mem : a ∈ F.enteringTreeVerts y := mem_enteringTreeVerts_of_finset ha
    have hqa : q = ⟨a, ha_mem⟩ := by
      by_contra hne
      have hreach : ReflTransGen (G.induce (F.enteringTreeVerts y)).Adj ⟨a, ha_mem⟩ q :=
        hq_spec.2 ⟨a, ha_mem⟩
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact hne rfl
      | @head c d hcd _ =>
        have hGd : G.Adj a d.1 := Digraph.induce_adj.mp hcd
        have hbd : b = d.1 := hG_ef.eq_of_adj_left hab hGd
        exact hb (mem_enteringTreeFinset_iff.mpr (hbd ▸ d.2))
    intro z hz
    have hz_mem : z ∈ F.enteringTreeVerts y := mem_enteringTreeVerts_of_finset hz
    have hz_ind : ReflTransGen (G.induce (F.enteringTreeVerts y)).Adj ⟨z, hz_mem⟩ ⟨a, ha_mem⟩ :=
      hqa ▸ hq_spec.2 ⟨z, hz_mem⟩
    have hlift : ∀ {u w : F.enteringTreeVerts y},
        ReflTransGen (G.induce (F.enteringTreeVerts y)).Adj u w → ReflTransGen G.Adj u.1 w.1 := by
      intro u w huw
      induction huw with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)
    exact hlift hz_ind
  have h_Fx_to_Gx : ∀ z ∈ F.enteringTreeFinset x, z ∈ G.enteringTreeFinset x := by
    intro z hz
    have hzx : ReflTransGen F.Adj z x := mem_enteringTreeFinset_iff.mp hz
    have hyF_sink : F.IsSink y := mem_enteringRootFinset_iff.mp hy
    have hdj : Disjoint (F.enteringTreeVerts x) (F.enteringTreeVerts y) :=
      hF_ef.disjoint_enteringTreeVerts hxF_sink hyF_sink hxy
    have hG_lift : ∀ {u : V}, ReflTransGen F.Adj u x → ReflTransGen G.Adj u x := by
      intro u hu
      induction hu using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head c d hcd hdx ih_d =>
        have hc_not_y : c ∉ F.enteringTreeVerts y := Set.disjoint_left.mp hdj (.head hcd hdx)
        exact .head ((hDesc.1.adj_iff_of_notMem_enteringTreeVerts hc_not_y).mpr hcd) ih_d
    exact mem_enteringTreeFinset_iff.mpr (hG_lift hzx)
  have h_vert_iff : ∀ z : V, z ∈ G.enteringTreeFinset x ↔
      z ∈ F.enteringTreeFinset x ∨ z ∈ F.enteringTreeFinset y := by
    intro z
    constructor
    · intro hz
      by_cases hzy : z ∈ F.enteringTreeFinset y
      · exact Or.inr hzy
      · left
        have hzxG : ReflTransGen G.Adj z x := mem_enteringTreeFinset_iff.mp hz
        have hnot_y : z ∉ F.enteringTreeVerts y := by simpa using hzy
        have hstep : ∀ {u w : V}, ReflTransGen G.Adj u w → u ∉ F.enteringTreeVerts y →
            ReflTransGen F.Adj u w := by
          intro u w huw hu
          induction huw using Relation.ReflTransGen.head_induction_on with
          | refl => exact .refl
          | @head c d hcd _ ih_d =>
            have hcdF : F.Adj c d := (hDesc.1.adj_iff_of_notMem_enteringTreeVerts hu).mp hcd
            have hd_not_y : d ∉ F.enteringTreeVerts y := by
              intro hd
              have hmem : c ∈ F.inCutSet (F.enteringTreeVerts y) := ⟨hu, d, hd, hcdF⟩
              rw [F.inCutSet_enteringTreeVerts_eq_empty y] at hmem
              exact hmem
            exact .head hcdF (ih_d hd_not_y)
        exact mem_enteringTreeFinset_iff.mpr (hstep hzxG hnot_y)
    · rintro (hzx | hzy)
      · exact h_Fx_to_Gx z hzx
      · have hza : ReflTransGen G.Adj z a := h_all_reach_a z hzy
        have hbxG : ReflTransGen G.Adj b x := mem_enteringTreeFinset_iff.mp (h_Fx_to_Gx b hbx)
        exact mem_enteringTreeFinset_iff.mpr ((hza.tail hab).trans hbxG)
  refine ⟨hxG, h_vert_iff, ?_⟩
  have hGx_eq : G.enteringTreeFinset x = F.enteringTreeFinset x ∪ F.enteringTreeFinset y := by
    ext z; simp [h_vert_iff z]
  have hdj : Disjoint (F.enteringTreeFinset x) (F.enteringTreeFinset y) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact hxy (hF_ef.eq_root_of_mem_enteringTreeVerts hxF_sink (mem_enteringRootFinset_iff.mp hy)
      (mem_enteringTreeFinset_iff.mp hzx) (mem_enteringTreeFinset_iff.mp hzy))
  have hG_w : arcWeightOn v G (G.enteringTreeFinset x) =
      arcWeightOn v G (F.enteringTreeFinset x) + arcWeightOn v G (F.enteringTreeFinset y) := by
    rw [hGx_eq, arcWeightOn_union v G hdj]
  have hGx_lam := (property3 hG hxG).2.2.1
  have hFx_lam := (property3 hF hx).2.2.1
  have hGy_lam := (theorem2 hF hy hDesc).mp hG |>.1
  have hG_Fx_eq : arcWeightOn v G (F.enteringTreeFinset x) =
      arcWeightOn v F (F.enteringTreeFinset x) := by
    refine arcWeightOn_congr fun u hu w ↦ ?_
    have hu_not_y : u ∉ F.enteringTreeVerts y := by
      have := Finset.disjoint_left.mp hdj hu
      simpa using this
    exact hDesc.1.adj_iff_of_notMem_enteringTreeVerts hu_not_y
  rw [hGx_lam, hFx_lam, ← hGy_lam, hG_w, hG_Fx_eq]
  norm_cast

end RelatedForestsAndCriteria

end Papers.arxiv_2504_14484
