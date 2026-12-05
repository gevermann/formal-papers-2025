module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18629.CountingTrees
public import Papers.arxiv_2507_18629.SpreadPreliminaries
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Distributions.Uniform

/-!
# Spanning-Tree Families, One-Edge Extension Probabilities, and Tree Spreadness

This module formalizes finite spanning-tree families, the one-edge extension probability formula
and bound, and the $(n / 2, n - 1)$-spreadness of $\mathcal{T}_n$ from Pitchayut
Saengrungkongka, *"On $t$-intersecting Families of
Spanning Trees"* (`arXiv:2507.18629v1`, Sections 5 and 5.1):

1. **Finite spanning-tree families**: `spanningTreeFinset` and `treeEdgeFamily` with diamond-free
   membership, injectivity, cardinality, uniformity, and star-cardinality APIs.
2. **Exact one-edge extension probability & `cor:prob_edge`**:
   `ncard_spanningTrees_sup_edge_eq`, `ncard_spanningTrees_containing_insert_edge_le`,
   `card_filter_mem_edgeSet_le`, `prob_edge_le`, and the `Fin 3` erratum witness
   `exists_mem_edgeSet_prob_gt_two_div_card_fin_three`.
3. **Tree spreadness**: `treeEdgeFamily_isRTSpread`, proving that
   $\mathcal{T}_n$ is $(|V| / 2, |V| - 1)$-spread.

## Main declarations

- `Papers.arxiv_2507_18629.spanningTreeFinset`, `Papers.arxiv_2507_18629.treeEdgeFamily`
- `Papers.arxiv_2507_18629.card_starAt_treeEdgeFamily_eq`,
  `Papers.arxiv_2507_18629.card_starAt_treeEdgeFamily_eq_card_filter`
- `Papers.arxiv_2507_18629.ncard_spanningTrees_sup_edge_eq`,
  `Papers.arxiv_2507_18629.ncard_spanningTrees_containing_insert_edge_le`,
  `Papers.arxiv_2507_18629.card_filter_mem_edgeSet_le`,
  `Papers.arxiv_2507_18629.prob_edge_le`,
  `Papers.arxiv_2507_18629.exists_mem_edgeSet_prob_gt_two_div_card_fin_three`
- `Papers.arxiv_2507_18629.treeEdgeFamily_isRTSpread`

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`):

- `\label{cor:tree_spread}` (lines 636–639): `treeEdgeFamily_isRTSpread`.
- `\label{cor:prob_edge}` (lines 803–809): `prob_edge_le`, `card_filter_mem_edgeSet_le`.

## Formalization Notes

- **`\label{cor:prob_edge}` (lines 803–806 of `arXiv:2507.18629v1`)**: states
  $\mathbb{P}(A_e) \le 2 / n$ "for any edge $e$", omitting the condition $e \notin E(F)$. When
  $e \in E(F)$, $\mathbb{P}(A_e) = 1 > 2 / n$ for $n \ge 3$
  (`exists_mem_edgeSet_prob_gt_two_div_card_fin_three`).
-/

public section

namespace Papers.arxiv_2507_18629

open Finset MeasureTheory SimpleGraph

/-! ### 1. Spanning-Tree Finsets and the Uniform Tree-Edge Family -/

section TreeFamilies

/-- Finite set of all spanning trees on a finite vertex type `V`. -/
noncomputable def spanningTreeFinset (V : Type*) [Finite V] : Finset (SimpleGraph V) :=
  (Set.toFinite {T : SimpleGraph V | T.IsTree}).toFinset

/-- Definitional unfolding of `spanningTreeFinset`. -/
theorem spanningTreeFinset_def (V : Type*) [Finite V] :
    spanningTreeFinset V = (Set.toFinite {T : SimpleGraph V | T.IsTree}).toFinset := by
  rfl

/-- Membership characterization of `spanningTreeFinset`. -/
@[simp, grind =]
theorem mem_spanningTreeFinset {V : Type*} [Finite V] {T : SimpleGraph V} :
    T ∈ spanningTreeFinset V ↔ T.IsTree := by
  simp [spanningTreeFinset_def]

/-- `card` of any filtered subset of `spanningTreeFinset V` equals its `Set.ncard`. -/
theorem card_filter_spanningTreeFinset_eq_ncard {V : Type*} [Finite V]
    (P : SimpleGraph V → Prop) [DecidablePred P] :
    ((spanningTreeFinset V).filter P).card = {T : SimpleGraph V | T.IsTree ∧ P T}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext T; simp

/-- Any acyclic graph `F` on a nonempty finite type extends to a spanning tree in
`spanningTreeFinset V`. -/
theorem exists_mem_spanningTreeFinset_of_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) :
    ∃ T ∈ spanningTreeFinset V, F ≤ T := by
  have _ := Fintype.ofFinite V
  obtain ⟨T, hFT, _, hT⟩ :=
    (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hF
  exact ⟨T, mem_spanningTreeFinset.mpr hT, hFT⟩

/-- The finite set family of edge finsets of all spanning trees on `V`. -/
noncomputable def treeEdgeFamily (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (Finset (Sym2 V)) :=
  (spanningTreeFinset V).image (fun T ↦ @SimpleGraph.edgeFinset V T (Fintype.ofFinite _))

/-- Definitional unfolding of `treeEdgeFamily`. -/
theorem treeEdgeFamily_def (V : Type*) [Fintype V] [DecidableEq V] :
    treeEdgeFamily V =
      (spanningTreeFinset V).image (fun T ↦ @SimpleGraph.edgeFinset V T (Fintype.ofFinite _)) := by
  rfl

/-- Membership characterization of `treeEdgeFamily` in terms of `T.edgeSet`. -/
theorem mem_treeEdgeFamily {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)} :
    E ∈ treeEdgeFamily V ↔ ∃ T : SimpleGraph V, T.IsTree ∧ (E : Set (Sym2 V)) = T.edgeSet := by
  rw [treeEdgeFamily_def, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, mem_spanningTreeFinset.mp hT, by simp⟩
  · rintro ⟨T, hT, hE⟩
    refine ⟨T, mem_spanningTreeFinset.mpr hT, Finset.coe_injective ?_⟩
    simpa [SimpleGraph.coe_edgeFinset] using hE.symm

/-- Diamond-free membership characterization of `T.edgeFinset` in `treeEdgeFamily V`. -/
@[simp]
theorem edgeFinset_mem_treeEdgeFamily {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] :
    T.edgeFinset ∈ treeEdgeFamily V ↔ T.IsTree := by
  rw [mem_treeEdgeFamily]
  refine ⟨fun ⟨T', hT', hE⟩ ↦ ?_, fun hT ↦ ⟨T, hT, by simp⟩⟩
  rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_inj] at hE
  exact hE ▸ hT'

/-- Injectivity of `SimpleGraph.edgeFinset` across arbitrary `Fintype` instances. -/
theorem edgeFinset_injective {V : Type*} (T₁ T₂ : SimpleGraph V)
    [Fintype T₁.edgeSet] [Fintype T₂.edgeSet] (h : T₁.edgeFinset = T₂.edgeFinset) :
    T₁ = T₂ := by
  have hset : (T₁.edgeFinset : Set (Sym2 V)) = (T₂.edgeFinset : Set (Sym2 V)) :=
    congrArg (fun s : Finset (Sym2 V) ↦ (s : Set (Sym2 V))) h
  exact SimpleGraph.edgeSet_inj.mp (by simpa only [SimpleGraph.coe_edgeFinset] using hset)

/-- The edge family `treeEdgeFamily V` has the same cardinality as `spanningTreeFinset V`. -/
theorem card_treeEdgeFamily (V : Type*) [Fintype V] [DecidableEq V] :
    (treeEdgeFamily V).card = (spanningTreeFinset V).card :=
  Finset.card_image_of_injective _ fun T₁ T₂ h ↦
    @edgeFinset_injective V T₁ T₂ (Fintype.ofFinite _) (Fintype.ofFinite _) h

/-- Every edge set in `treeEdgeFamily V` has cardinality `Fintype.card V - 1`. -/
theorem sized_treeEdgeFamily (V : Type*) [Fintype V] [DecidableEq V] :
    (treeEdgeFamily V : Set (Finset (Sym2 V))).Sized (Fintype.card V - 1) := by
  intro E hE
  obtain ⟨T, hT, hET⟩ := mem_treeEdgeFamily.mp (Finset.mem_coe.mp hE)
  have hnc := hT.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, ← hET, Set.ncard_coe_finset] at hnc
  omega

/-- Stars in `treeEdgeFamily V` count spanning trees containing a prescribed edge finset `S`. -/
theorem card_starAt_treeEdgeFamily_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Sym2 V)) :
    #((treeEdgeFamily V).starAt S) =
      {T : SimpleGraph V | T.IsTree ∧ (S : Set (Sym2 V)) ⊆ T.edgeSet}.ncard := by
  classical
  let _ := Classical.decPred (fun T : SimpleGraph V ↦ (S : Set (Sym2 V)) ⊆ T.edgeSet)
  rw [← card_filter_spanningTreeFinset_eq_ncard]
  refine Finset.card_bij (fun E _ ↦ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) ?_ ?_ ?_
  · intro E hE
    obtain ⟨hEmem, hSE⟩ := Finset.mem_starAt.mp hE
    obtain ⟨T, hT, hET⟩ := mem_treeEdgeFamily.mp hEmem
    rw [show SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) = T by
      rw [hET, SimpleGraph.fromEdgeSet_edgeSet]]
    exact Finset.mem_filter.mpr ⟨mem_spanningTreeFinset.mpr hT, hET ▸ Finset.coe_subset.mpr hSE⟩
  · intro E₁ hE₁ E₂ hE₂ hEq
    obtain ⟨T₁, _, hET₁⟩ := mem_treeEdgeFamily.mp (Finset.mem_starAt.mp hE₁).1
    obtain ⟨T₂, _, hET₂⟩ := mem_treeEdgeFamily.mp (Finset.mem_starAt.mp hE₂).1
    have h1 : SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 V)) = T₁ := by
      rw [hET₁, SimpleGraph.fromEdgeSet_edgeSet]
    have h2 : SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 V)) = T₂ := by
      rw [hET₂, SimpleGraph.fromEdgeSet_edgeSet]
    rw [hEq, h2] at h1
    exact Finset.coe_injective (by rw [hET₁, hET₂, h1])
  · intro T hT
    obtain ⟨hTmem, hST⟩ := Finset.mem_filter.mp hT
    have hTtree : T.IsTree := mem_spanningTreeFinset.mp hTmem
    let E : Finset (Sym2 V) := @SimpleGraph.edgeFinset V T (Fintype.ofFinite _)
    refine ⟨E, Finset.mem_starAt.mpr ⟨mem_treeEdgeFamily.mpr ⟨T, hTtree, by simp [E]⟩, ?_⟩, ?_⟩
    · rw [← Finset.coe_subset]; simpa [E] using hST
    · simp [E]

/-- When no edge of `S` is a diagonal loop, `#((treeEdgeFamily V).starAt S)` equals the number
of spanning trees in `spanningTreeFinset V` containing `SimpleGraph.fromEdgeSet (S : Set (Sym2 V))`.
-/
theorem card_starAt_treeEdgeFamily_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    [DecidablePred (fun T : SimpleGraph V ↦ SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤ T)] :
    #((treeEdgeFamily V).starAt S) =
      ((spanningTreeFinset V).filter
        (fun T ↦ SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤ T)).card := by
  let _ := Classical.decPred (fun T : SimpleGraph V ↦ (S : Set (Sym2 V)) ⊆ T.edgeSet)
  rw [card_starAt_treeEdgeFamily_eq, ← card_filter_spanningTreeFinset_eq_ncard]
  congr 1; ext T
  simp only [Finset.mem_filter, mem_spanningTreeFinset, SimpleGraph.fromEdgeSet_le,
    and_congr_right_iff]
  refine fun _ ↦ ⟨fun h ↦ Set.sdiff_subset.trans h, fun h e he ↦ ?_⟩
  exact h ⟨he, by simpa [Sym2.mem_diagSet] using hS e he⟩

end TreeFamilies

/-! ### 2. One-Edge Extension Probability, `cor:prob_edge`, and `cor:tree_spread` -/

section TreeSpread

private lemma reachable_sup_edge_iff {V : Type*} {F : SimpleGraph V} {u v : V}
    (huv_not : ¬ F.Reachable u v) (x y : V) :
    (F ⊔ SimpleGraph.edge u v).Reachable x y ↔
      F.Reachable x y ∨
        (F.Reachable x u ∧ F.Reachable y v) ∨
        (F.Reachable x v ∧ F.Reachable y u) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons a b c hab _ ih =>
      rcases (SimpleGraph.sup_adj _ _ _ _).mp hab with hFab | hed
      · rcases ih with hbc | ⟨hbu, hcv⟩ | ⟨hbv, hcu⟩
        · exact Or.inl (hFab.reachable.trans hbc)
        · exact Or.inr (Or.inl ⟨hFab.reachable.trans hbu, hcv⟩)
        · exact Or.inr (Or.inr ⟨hFab.reachable.trans hbv, hcu⟩)
      · rw [SimpleGraph.edge_adj] at hed
        rcases hed with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · rcases ih with hvc | ⟨hvu, _⟩ | ⟨_, hcu⟩
          · exact Or.inr (Or.inl ⟨Reachable.refl _, hvc.symm⟩)
          · exact (huv_not hvu.symm).elim
          · exact Or.inl hcu.symm
        · rcases ih with huc | ⟨_, hcv⟩ | ⟨huv, _⟩
          · exact Or.inr (Or.inr ⟨Reachable.refl _, huc.symm⟩)
          · exact Or.inl hcv.symm
          · exact (huv_not huv).elim
  · have hF_le : F ≤ F ⊔ SimpleGraph.edge u v := le_sup_left
    have huv_adj : (F ⊔ SimpleGraph.edge u v).Adj u v := by
      refine Or.inr ?_
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, fun h ↦ huv_not (h ▸ .refl u)⟩
    rintro (hxy | ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩)
    · exact hxy.mono hF_le
    · exact (hxu.mono hF_le).trans (huv_adj.reachable.trans (hyv.symm.mono hF_le))
    · exact (hxv.mono hF_le).trans (huv_adj.symm.reachable.trans (hyu.symm.mono hF_le))

/-- **Exact one-edge extension formula**: when `F` is acyclic on a nonempty finite vertex type `V`
and `u, v` lie in distinct connected components of `F`, the fraction of spanning trees extending `F`
that contain `edge u v` equals `(1 / |V|) * (1 / |c_u| + 1 / |c_v|)`. -/
theorem ncard_spanningTrees_sup_edge_eq {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) {u v : V} (hreach : ¬ F.Reachable u v) :
    ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ SimpleGraph.edge u v) ≤ T}.ncard : ℝ) =
      (1 / (Fintype.card V : ℝ)) *
        (1 / ((F.connectedComponentMk u).supp.ncard : ℝ) +
          1 / ((F.connectedComponentMk v).supp.ncard : ℝ)) *
        ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) := by
  classical
  have huv : u ≠ v := fun h ↦ hreach (h ▸ .refl u)
  let F' := F ⊔ SimpleGraph.edge u v
  have hF' : F'.IsAcyclic := hF.sup_edge_of_not_reachable hreach
  let cu := F.connectedComponentMk u
  let cv := F.connectedComponentMk v
  have hcu_cv : cu ≠ cv := fun h ↦ hreach (ConnectedComponent.exact h)
  let c₀ := F'.connectedComponentMk u
  let q : F.ConnectedComponent → F'.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE le_sup_left)
  have hqc : ∀ x : V, q (F.connectedComponentMk x) = F'.connectedComponentMk x := fun _ ↦ rfl
  have hq_cu : q cu = c₀ := rfl
  have hq_cv : q cv = c₀ := by
    have hadj : F'.Adj u v := Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    exact (ConnectedComponent.sound hadj.reachable).symm
  have hq_eq_iff : ∀ c₁ c₂ : F.ConnectedComponent,
      q c₁ = q c₂ ↔ c₁ = c₂ ∨ (c₁ = cu ∧ c₂ = cv) ∨ (c₁ = cv ∧ c₂ = cu) := by
    intro c₁ c₂
    induction c₁ using ConnectedComponent.ind with | _ x =>
    induction c₂ using ConnectedComponent.ind with | _ y =>
    simp only [hqc, ConnectedComponent.eq, cu, cv]
    exact reachable_sup_edge_iff hreach x y
  have hc₀_supp : c₀.supp = cu.supp ∪ cv.supp := by
    ext x
    simp only [c₀, cu, cv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_union]
    rw [reachable_sup_edge_iff hreach x u]
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h, Reachable.refl _⟩)
  have hc₀_card : c₀.supp.ncard = cu.supp.ncard + cv.supp.ncard := by
    rw [hc₀_supp, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [ConnectedComponent.mem_supp_iff] at hx₁ hx₂
      exact hcu_cv (hx₁.symm.trans hx₂)
  have hq_supp : ∀ c : F.ConnectedComponent, c ≠ cu → c ≠ cv → (q c).supp = c.supp := by
    intro c h1 h2
    induction c using ConnectedComponent.ind with | _ x =>
    ext y
    simp only [hqc, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    rw [reachable_sup_edge_iff hreach y x]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨_, hxv⟩ | ⟨_, hxu⟩)
    · exact h
    · exact (h2 (ConnectedComponent.sound hxv)).elim
    · exact (h1 (ConnectedComponent.sound hxu)).elim
  let R : Finset F.ConnectedComponent := (Finset.univ.erase cu).erase cv
  let R' : Finset F'.ConnectedComponent := Finset.univ.erase c₀
  have hcv_in : cv ∈ Finset.univ.erase cu := Finset.mem_erase.mpr ⟨hcu_cv.symm, Finset.mem_univ _⟩
  have hmap : ∀ c ∈ R, q c ∈ R' := fun c hc ↦ by
    have h1 : c ≠ cv := (Finset.mem_erase.mp hc).1
    have h2 : c ≠ cu := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    refine Finset.mem_erase.mpr ⟨fun hq0 ↦ ?_, Finset.mem_univ _⟩
    rcases (hq_eq_iff c cu).mp (hq0.trans hq_cu.symm) with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | exact h2 rfl | exact h1 rfl
  have hinj : ∀ c₁ ∈ R, ∀ c₂ ∈ R, q c₁ = q c₂ → c₁ = c₂ := fun c₁ hc₁ _ _ hqeq ↦ by
    have h1 : c₁ ≠ cv := (Finset.mem_erase.mp hc₁).1
    have h2 : c₁ ≠ cu := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₁).2).1
    rcases (hq_eq_iff c₁ _).mp hqeq with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | rfl | exact (h2 rfl).elim | exact (h1 rfl).elim
  have hsurj : ∀ d ∈ R', ∃ c, ∃ (_ : c ∈ R), q c = d := fun d hd ↦ by
    induction d using ConnectedComponent.ind with | _ x =>
    refine ⟨F.connectedComponentMk x, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
      ⟨?_, Finset.mem_univ _⟩⟩, rfl⟩
    · intro heq; exact (Finset.mem_erase.mp hd).1 (by rw [← hqc x, heq, hq_cv])
    · intro heq; exact (Finset.mem_erase.mp hd).1 (by rw [← hqc x, heq, hq_cu])
  have hsupp_R : ∀ c ∈ R, (q c).supp.ncard = c.supp.ncard := fun c hc ↦ by
    have h1 : c ≠ cv := (Finset.mem_erase.mp hc).1
    have h2 : c ≠ cu := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    rw [hq_supp c h2 h1]
  have hprod_F' : ∏ d : F'.ConnectedComponent, (d.supp.ncard : ℝ) =
      ((cu.supp.ncard : ℝ) + (cv.supp.ncard : ℝ)) * ∏ c ∈ R, (c.supp.ncard : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
      show (c₀.supp.ncard : ℝ) = (cu.supp.ncard : ℝ) + (cv.supp.ncard : ℝ) by
        exact_mod_cast hc₀_card]
    congr 1
    exact (Finset.prod_bij (fun c _ ↦ q c) hmap hinj hsurj
      fun c hc ↦ by simp [hsupp_R c hc]).symm
  have hprod_F : ∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ) =
      (cu.supp.ncard : ℝ) * (cv.supp.ncard : ℝ) * ∏ c ∈ R, (c.supp.ncard : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ cu),
      ← Finset.mul_prod_erase (Finset.univ.erase cu) _ hcv_in, mul_assoc]
  have hsum_bij : ∑ d ∈ R', ((d.supp.ncard : ℤ) - 1) = ∑ c ∈ R, ((c.supp.ncard : ℤ) - 1) :=
    (Finset.sum_bij (fun c _ ↦ q c) hmap hinj hsurj fun c hc ↦ by simp [hsupp_R c hc]).symm
  have hsum_F' : ∑ d : F'.ConnectedComponent, ((d.supp.ncard : ℤ) - 1) =
      (∑ c : F.ConnectedComponent, ((c.supp.ncard : ℤ) - 1)) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀),
      ← Finset.add_sum_erase Finset.univ (fun c ↦ ((c.supp.ncard : ℤ) - 1)) (Finset.mem_univ cu),
      ← Finset.add_sum_erase (Finset.univ.erase cu) _ hcv_in]
    change ((c₀.supp.ncard : ℤ) - 1) + ∑ d ∈ R', ((d.supp.ncard : ℤ) - 1) = _
    rw [hsum_bij, show (c₀.supp.ncard : ℤ) = (cu.supp.ncard : ℤ) + (cv.supp.ncard : ℤ) by
      exact_mod_cast hc₀_card]
    ring
  rw [card_spanningTrees_containing_real_eq hF', card_spanningTrees_containing_real_eq hF,
    hprod_F', hprod_F, hsum_F']
  set E := (Fintype.card V : ℤ) - 2 - ∑ c : F.ConnectedComponent, ((c.supp.ncard : ℤ) - 1)
  have hexp_eq : (Fintype.card V : ℤ) - 2 -
      ((∑ c : F.ConnectedComponent, ((c.supp.ncard : ℤ) - 1)) + 1) = E - 1 := by ring
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqu : (0 : ℝ) < (F.connectedComponentMk u).supp.ncard :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr
      (F.connectedComponentMk u).nonempty_supp)
  have hqv : (0 : ℝ) < (F.connectedComponentMk v).supp.ncard :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr
      (F.connectedComponentMk v).nonempty_supp)
  have hpow : (Fintype.card V : ℝ) ^ (E - 1) =
      (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ) ^ E := by
    rw [zpow_sub_one₀ hn_pos.ne', mul_comm]
  rw [hexp_eq, hpow]
  dsimp only [cu, cv]
  field_simp
  ring

private lemma ncard_spanningTrees_sup_edge_le {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) {u v : V} (huv : u ≠ v) (huv_not : ¬ F.Adj u v) :
    ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ SimpleGraph.edge u v) ≤ T}.ncard : ℝ) ≤
      (2 / (Fintype.card V : ℝ)) * ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) := by
  classical
  let F' := F ⊔ SimpleGraph.edge u v
  by_cases hreach : F.Reachable u v
  · have hnot_acyc : ¬ F'.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
      rintro ⟨_, h⟩
      rcases h hreach with rfl | hadj
      · exact huv rfl
      · exact huv_not hadj
    have hemp : {T : SimpleGraph V | T.IsTree ∧ F' ≤ T} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hT hFT
      exact hnot_acyc (hT.isAcyclic.anti hFT)
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity
  · rw [ncard_spanningTrees_sup_edge_eq hF hreach]
    have hqu : (1 : ℝ) ≤ (F.connectedComponentMk u).supp.ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (F.connectedComponentMk u).nonempty_supp
    have hqv : (1 : ℝ) ≤ (F.connectedComponentMk v).supp.ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (F.connectedComponentMk v).nonempty_supp
    have hinv_u : 1 / ((F.connectedComponentMk u).supp.ncard : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hqu
    have hinv_v : 1 / ((F.connectedComponentMk v).supp.ncard : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hqv
    have hfac : (1 / (Fintype.card V : ℝ)) *
        (1 / ((F.connectedComponentMk u).supp.ncard : ℝ) +
          1 / ((F.connectedComponentMk v).supp.ncard : ℝ)) ≤ 2 / (Fintype.card V : ℝ) := by
      calc (1 / (Fintype.card V : ℝ)) *
            (1 / ((F.connectedComponentMk u).supp.ncard : ℝ) +
              1 / ((F.connectedComponentMk v).supp.ncard : ℝ))
          ≤ (1 / (Fintype.card V : ℝ)) * (1 + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add hinv_u hinv_v) (by positivity)
        _ = 2 / (Fintype.card V : ℝ) := by ring
    exact mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)

/-- **One-edge extension ratio bound**: for an acyclic graph `F` on a nonempty finite vertex
type `V` and any edge `e ∉ F.edgeSet`, the number of spanning trees extending `F` and containing
`e` is at most `(2 / Fintype.card V) * |𝒯ₙ[F]|`. -/
theorem ncard_spanningTrees_containing_insert_edge_le {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) {e : Sym2 V} (he : e ∉ F.edgeSet) :
    ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧ e ∈ T.edgeSet}.ncard : ℝ) ≤
      (2 / (Fintype.card V : ℝ)) * ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have hemp : {T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧ s(u, u) ∈ T.edgeSet} = ∅ := by
        ext T; simp
      rw [hemp, Set.ncard_empty, Nat.cast_zero]
      positivity
    · have huv_not : ¬ F.Adj u v := by simpa using he
      have hset : {T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧ s(u, v) ∈ T.edgeSet} =
          {T : SimpleGraph V | T.IsTree ∧ (F ⊔ SimpleGraph.edge u v) ≤ T} := by
        ext T; simp [sup_le_iff, huv]
      rw [hset]
      exact ncard_spanningTrees_sup_edge_le hF huv huv_not

/-- **Edge probability bound (`\label{cor:prob_edge}`, Finset counting form)**: for an acyclic
graph `F` on a nonempty finite type `V` and `e ∉ F.edgeSet`, at most a `2 / |V|` fraction of
spanning trees containing `F` contain `e`. -/
theorem card_filter_mem_edgeSet_le {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) {e : Sym2 V} (he : e ∉ F.edgeSet)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ e ∈ T.edgeSet)] :
    ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
        (fun T ↦ e ∈ T.edgeSet)).card : ℝ) ≤
      (2 / (Fintype.card V : ℝ)) *
        (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card : ℝ) := by
  classical
  have h1 : (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
      (fun T ↦ e ∈ T.edgeSet)).card =
      {T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧ e ∈ T.edgeSet}.ncard := by
    rw [Finset.filter_filter, card_filter_spanningTreeFinset_eq_ncard]
  have h2 : ((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card =
      {T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard :=
    card_filter_spanningTreeFinset_eq_ncard _
  rw [h1, h2]
  exact ncard_spanningTrees_containing_insert_edge_le hF he

private lemma measurableSingletonClass_simpleGraph {V : Type*} [Finite V] :
    MeasurableSingletonClass (SimpleGraph V) := by
  refine ⟨fun G₀ ↦ ?_⟩
  have hpre : ({G₀} : Set (SimpleGraph V)) = SimpleGraph.Adj ⁻¹' {G₀.Adj} := by
    ext G; simp [SimpleGraph.adj_inj]
  rw [hpre]
  exact (measurableSet_singleton G₀.Adj).preimage SimpleGraph.measurable_adj

/-- **Edge probability bound (`\label{cor:prob_edge}`, probability form)**: under the uniform
measure on spanning trees containing an acyclic graph `F`, any edge `e ∉ F.edgeSet` appears with
probability at most `2 / Fintype.card V`. -/
theorem prob_edge_le {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) {e : Sym2 V} (he : e ∉ F.edgeSet)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)] :
    (Measure.uniformOfFinset ((spanningTreeFinset V).filter (fun T ↦ F ≤ T))).real
        {T : SimpleGraph V | e ∈ T.edgeSet} ≤
      2 / (Fintype.card V : ℝ) := by
  classical
  let _ : MeasurableSingletonClass (SimpleGraph V) := measurableSingletonClass_simpleGraph
  set Ω₀ := (spanningTreeFinset V).filter (fun T ↦ F ≤ T)
  obtain ⟨T₀, hT₀, hFT₀⟩ := exists_mem_spanningTreeFinset_of_isAcyclic hF
  have hΩ₀_pos : (0 : ℝ) < Ω₀.card :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨T₀, Finset.mem_filter.mpr ⟨hT₀, hFT₀⟩⟩)
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_le_iff₀ hΩ₀_pos]
  refine le_trans (le_of_eq ?_) (card_filter_mem_edgeSet_le hF he)
  norm_cast
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
  congr 1; ext T; simp [Ω₀]

/-- **Erratum witness for `\label{cor:prob_edge}`**: when `e ∈ F.edgeSet`, the bound
`ℙ(A_e) ≤ 2 / n` fails. On `Fin 3` with `F = SimpleGraph.edge 0 1` and `e = s(0, 1) ∈ F.edgeSet`,
every tree extending `F` contains `e`, giving probability `1 > 2 / 3`. -/
theorem exists_mem_edgeSet_prob_gt_two_div_card_fin_three :
    ∃ (F : SimpleGraph (Fin 3)) (e : Sym2 (Fin 3)),
      F.IsAcyclic ∧ ¬ e.IsDiag ∧ e ∈ F.edgeSet ∧
      ∀ [DecidablePred (fun T : SimpleGraph (Fin 3) ↦ F ≤ T)],
        ((spanningTreeFinset (Fin 3)).filter (fun T ↦ F ≤ T)).Nonempty ∧
        (Measure.uniformOfFinset
          ((spanningTreeFinset (Fin 3)).filter (fun T ↦ F ≤ T))).real
            {T : SimpleGraph (Fin 3) | e ∈ T.edgeSet} = 1 ∧
        (2 : ℝ) / (Fintype.card (Fin 3) : ℝ) <
          (Measure.uniformOfFinset
            ((spanningTreeFinset (Fin 3)).filter (fun T ↦ F ≤ T))).real
              {T : SimpleGraph (Fin 3) | e ∈ T.edgeSet} := by
  let F : SimpleGraph (Fin 3) := SimpleGraph.edge (0 : Fin 3) 1
  let e : Sym2 (Fin 3) := s((0 : Fin 3), 1)
  have hF_acyc : F.IsAcyclic := by
    rw [show F = ⊥ ⊔ SimpleGraph.edge (0 : Fin 3) 1 from (bot_sup_eq _).symm]
    exact (SimpleGraph.isAcyclic_bot (V := Fin 3)).sup_edge_of_not_reachable (by simp)
  have he_diag : ¬ e.IsDiag := by simp [e]
  have heF : e ∈ F.edgeSet := by simp [F, e]
  refine ⟨F, e, hF_acyc, he_diag, heF, fun {_} ↦ ?_⟩
  classical
  let _ : MeasurableSingletonClass (SimpleGraph (Fin 3)) := measurableSingletonClass_simpleGraph
  set Ω₀ := (spanningTreeFinset (Fin 3)).filter (fun T ↦ F ≤ T)
  obtain ⟨T₀, hT₀, hFT₀⟩ := exists_mem_spanningTreeFinset_of_isAcyclic hF_acyc
  have hne : Ω₀.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨hT₀, hFT₀⟩⟩
  have hprob : (Measure.uniformOfFinset Ω₀).real {T : SimpleGraph (Fin 3) | e ∈ T.edgeSet} = 1 := by
    rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
    norm_cast
    congr 1
    ext T
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hT
    exact SimpleGraph.edgeSet_mono (Finset.mem_filter.mp hT).2 heF
  refine ⟨hne, hprob, ?_⟩
  rw [hprob, Fintype.card_fin]
  norm_num

/-- **`\label{cor:tree_spread}`**: the spanning-tree edge family `treeEdgeFamily V` on a nonempty
finite vertex type `V` is `(|V| / 2, |V| - 1)`-spread. -/
theorem treeEdgeFamily_isRTSpread (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    IsRTSpread ((Fintype.card V : ℝ) / 2) (Fintype.card V - 1) (treeEdgeFamily V) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine isRTSpread_iff.mpr ⟨by linarith, fun T _ S ↦ ?_⟩
  by_cases hTS : Disjoint T S
  · rw [Finset.card_starAt_linkAt_of_disjoint _ hTS, Finset.card_linkAt]
    have hinv : ((Fintype.card V : ℝ) / 2)⁻¹ = 2 / (Fintype.card V : ℝ) := by field_simp
    rw [hinv]
    clear hinv
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S' heS ih =>
      have hTS' : Disjoint T S' := hTS.mono_right (Finset.subset_insert e S')
      have heT : e ∉ T := fun he ↦ Finset.disjoint_left.mp hTS he (Finset.mem_insert_self e S')
      rw [Finset.card_insert_of_notMem heS, pow_succ', mul_assoc, Finset.union_insert]
      by_cases hne : ((treeEdgeFamily V).starAt (insert e (T ∪ S'))).Nonempty
      · obtain ⟨E₀, hE₀⟩ := hne
        obtain ⟨hE₀_mem, hsub₀⟩ := Finset.mem_starAt.mp hE₀
        obtain ⟨T₀, hT₀, hE₀_eq⟩ := mem_treeEdgeFamily.mp hE₀_mem
        have hdiag_U : ∀ e' ∈ T ∪ S', ¬ e'.IsDiag := fun e' he' ↦ by
          have he'T₀ : e' ∈ T₀.edgeSet := by
            rw [← hE₀_eq, Finset.mem_coe]
            exact hsub₀ (Finset.mem_insert_of_mem he')
          exact T₀.not_isDiag_of_mem_edgeSet he'T₀
        let U := T ∪ S'
        let F := SimpleGraph.fromEdgeSet (U : Set (Sym2 V))
        have hFT₀ : F ≤ T₀ := by
          rw [SimpleGraph.fromEdgeSet_le]
          intro e' he'
          have : e' ∈ (E₀ : Set (Sym2 V)) := Finset.coe_subset.mpr
            ((Finset.subset_insert e U).trans hsub₀) he'.1
          rwa [hE₀_eq] at this
        have hF_acyc : F.IsAcyclic := hT₀.isAcyclic.anti hFT₀
        have heF : e ∉ F.edgeSet := by
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          rintro ⟨heU, _⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp heU) with h | h
          · exact heT h
          · exact heS h
        have hcard_ins : (#((treeEdgeFamily V).starAt (insert e U)) : ℝ) =
            ({T' : SimpleGraph V | T'.IsTree ∧ F ≤ T' ∧ e ∈ T'.edgeSet}.ncard : ℝ) := by
          rw [card_starAt_treeEdgeFamily_eq]
          congr 2; ext T'
          simp only [Set.mem_ofPred_eq, Finset.coe_insert, Set.insert_subset_iff,
            SimpleGraph.fromEdgeSet_le, F]
          refine ⟨fun ⟨hT', heT', hUT'⟩ ↦ ⟨hT', Set.sdiff_subset.trans hUT', heT'⟩,
            fun ⟨hT', hFT', heT'⟩ ↦ ⟨hT', heT', fun e' he' ↦
              hFT' ⟨he', by simpa [Sym2.mem_diagSet] using hdiag_U e' he'⟩⟩⟩
        have hcard_U : (#((treeEdgeFamily V).starAt U) : ℝ) =
            ({T' : SimpleGraph V | T'.IsTree ∧ F ≤ T'}.ncard : ℝ) := by
          rw [card_starAt_treeEdgeFamily_eq]
          congr 2; ext T'
          simp only [Set.mem_ofPred_eq, SimpleGraph.fromEdgeSet_le, F]
          exact ⟨fun ⟨hT', hUT'⟩ ↦ ⟨hT', Set.sdiff_subset.trans hUT'⟩,
            fun ⟨hT', hFT'⟩ ↦ ⟨hT', fun e' he' ↦
              hFT' ⟨he', by simpa [Sym2.mem_diagSet] using hdiag_U e' he'⟩⟩⟩
        calc (#((treeEdgeFamily V).starAt (insert e U)) : ℝ)
            = ({T' : SimpleGraph V | T'.IsTree ∧ F ≤ T' ∧ e ∈ T'.edgeSet}.ncard : ℝ) := hcard_ins
          _ ≤ (2 / (Fintype.card V : ℝ)) *
                ({T' : SimpleGraph V | T'.IsTree ∧ F ≤ T'}.ncard : ℝ) :=
              ncard_spanningTrees_containing_insert_edge_le hF_acyc heF
          _ = (2 / (Fintype.card V : ℝ)) * (#((treeEdgeFamily V).starAt U) : ℝ) := by
              rw [hcard_U]
          _ ≤ (2 / (Fintype.card V : ℝ)) *
                ((2 / (Fintype.card V : ℝ)) ^ #S' * (#((treeEdgeFamily V).starAt T) : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih hTS') (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
  · have hemp : ((treeEdgeFamily V).linkAt T).starAt S = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hTS ((Finset.disjoint_of_mem_linkAt (Finset.mem_starAt.mp hP).1).symm.mono_right
          (Finset.mem_starAt.mp hP).2)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

end TreeSpread

end Papers.arxiv_2507_18629
