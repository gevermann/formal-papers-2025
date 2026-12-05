module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Ning Yang,
   "On decycling and forest numbers of Cartesian products of trees", arXiv:2501.06902,
   https://arxiv.org/abs/2501.06902, DOI: https://doi.org/10.1007/s40840-025-01972-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ForestNumber

/-!
# Matching Lower Bounds for Cartesian Products and Decycling Numbers of Tree Prisms

Formalization under standard Lean axioms of the matching-product lower bound, tree-prism
decycling and forest number formulas, and small path-grid evaluations from Ali Ghalavand, Sandi
Klavžar, and Ning Yang, *On decycling and forest numbers of Cartesian products of trees*
(`arXiv:2501.06902`, `GKN-Revised_version.tex`):

1. **Matching-product lower bound for Cartesian products**: any pair of edges `G₁.Adj a₁ b₁` and
   `G₂.Adj a₂ b₂` spans a `4`-cycle in `G₁ □ G₂`, forcing every feedback vertex set of `G₁ □ G₂`
   to intersect `{(a₁, a₂), (b₁, a₂), (b₁, b₂), (a₁, b₂)}`
   (`exists_mem_boxProd_four_cycle_of_isFeedbackVertexSet`); packing pairwise disjoint `4`-cycles
   across maximum matchings yields
   `G₁.maxMatchingSize * G₂.maxMatchingSize ≤ (G₁ □ G₂).decyclingNum`
   (`maxMatchingSize_mul_le_decyclingNum_boxProd`).
2. **Exact matching numbers of small path graphs**: `(pathGraph 2).maxMatchingSize = 1`,
   `(pathGraph 3).maxMatchingSize = 1`, and `(pathGraph 4).maxMatchingSize = 2`.
3. **Decycling and forest numbers of prisms over trees**: for any vertex cover `C` of a tree `T`,
   deleting the fiber slice `prismCoverSlice C 0` from `T □ pathGraph 2` leaves an induced tree
   (`isTree_induce_compl_prismCoverSlice`), so `prismCoverSlice C 0` is a feedback vertex set
   (`isFeedbackVertexSet_prismCoverSlice`); combining the matching-product lower bound with
   Kőnig–Egerváry duality yields `(T □ pathGraph 2).decyclingNum = T.maxMatchingSize`
   (`decyclingNum_boxProd_pathGraph_two`), its `completeGraph (Fin 2)` formulation
   (`decyclingNum_boxProd_completeGraph_fin_two`), the complementary forest number formula
   `(T □ pathGraph 2).forestNum = 2 * Fintype.card V - T.maxMatchingSize`
   (`forestNum_boxProd_pathGraph_two`), and the combined two-part statement
   (`decyclingNum_boxProd_matching_and_pathGraph_two`).
4. **Exact decycling numbers of small path grids**: `(pathGraph 2 □ pathGraph 2).decyclingNum = 1`,
   `(pathGraph 2 □ pathGraph 4).decyclingNum = 2` (hence
   `2 ≤ (pathGraph 2 □ pathGraph 4).decyclingNum`), and
   `(pathGraph 3 □ pathGraph 3).decyclingNum = 2`.

## Main declarations

- **Matching-product lower bound**:
  `Papers.arxiv_2501_06902.exists_mem_boxProd_four_cycle_of_isFeedbackVertexSet`,
  `Papers.arxiv_2501_06902.maxMatchingSize_mul_le_decyclingNum_boxProd`.
- **Small path matching numbers**:
  `Papers.arxiv_2501_06902.maxMatchingSize_pathGraph_two`,
  `Papers.arxiv_2501_06902.maxMatchingSize_pathGraph_three`,
  `Papers.arxiv_2501_06902.maxMatchingSize_pathGraph_four`.
- **Prisms over trees**:
  `Papers.arxiv_2501_06902.prismCoverSlice`,
  `Papers.arxiv_2501_06902.prismCoverSlice_def`,
  `Papers.arxiv_2501_06902.mem_prismCoverSlice`,
  `Papers.arxiv_2501_06902.isTree_induce_compl_prismCoverSlice`,
  `Papers.arxiv_2501_06902.isFeedbackVertexSet_prismCoverSlice`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_pathGraph_two`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_completeGraph_fin_two`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_pathGraph_two`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_matching_and_pathGraph_two`.
- **Small path grids**:
  `Papers.arxiv_2501_06902.decyclingNum_pathGraph_two_boxProd_two`,
  `Papers.arxiv_2501_06902.decyclingNum_pathGraph_two_boxProd_four`,
  `Papers.arxiv_2501_06902.two_le_decyclingNum_pathGraph_two_boxProd_four`,
  `Papers.arxiv_2501_06902.decyclingNum_pathGraph_three_boxProd_three`.

## Source correspondence

Corresponds to `GKN-Revised_version.tex` (`arXiv:2501.06902`):
- Abstract (line 44, `∇(T □ K₂) = α'(T)` and `∇(G₁ □ G₂) ≥ α'(G₁) α'(G₂)`):
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_completeGraph_fin_two`,
  `Papers.arxiv_2501_06902.maxMatchingSize_mul_le_decyclingNum_boxProd`.
- Section 3 (lines 150–180, Lemma 3.1 proof using `∇(P₂ □ P₄) ≥ 2` and Theorem 3.3 proof using
  `∇(P₂ □ P₂) = 1` and `∇(P₃ □ P₃) = 2`):
  `Papers.arxiv_2501_06902.maxMatchingSize_pathGraph_two`,
  `Papers.arxiv_2501_06902.maxMatchingSize_pathGraph_three`,
  `Papers.arxiv_2501_06902.maxMatchingSize_pathGraph_four`,
  `Papers.arxiv_2501_06902.decyclingNum_pathGraph_two_boxProd_two`,
  `Papers.arxiv_2501_06902.decyclingNum_pathGraph_two_boxProd_four`,
  `Papers.arxiv_2501_06902.two_le_decyclingNum_pathGraph_two_boxProd_four`,
  `Papers.arxiv_2501_06902.decyclingNum_pathGraph_three_boxProd_three`.
- Section 4 (lines 214–227, Theorem 4.3):
  `Papers.arxiv_2501_06902.exists_mem_boxProd_four_cycle_of_isFeedbackVertexSet`,
  `Papers.arxiv_2501_06902.maxMatchingSize_mul_le_decyclingNum_boxProd`,
  `Papers.arxiv_2501_06902.prismCoverSlice`,
  `Papers.arxiv_2501_06902.isTree_induce_compl_prismCoverSlice`,
  `Papers.arxiv_2501_06902.isFeedbackVertexSet_prismCoverSlice`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_pathGraph_two`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_pathGraph_two`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_matching_and_pathGraph_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_06902

open SimpleGraph

/-! ### 1. Matching-Product Lower Bound for Decycling Numbers -/

section MatchingProductBound

/-- If `G₁.Adj a₁ b₁` and `G₂.Adj a₂ b₂`, then every feedback vertex set `S` of the Cartesian
product `G₁ □ G₂` contains at least one of the four vertices `(a₁, a₂)`, `(b₁, a₂)`, `(b₁, b₂)`,
`(a₁, b₂)` spanning the induced `4`-cycle of the two edges. -/
theorem exists_mem_boxProd_four_cycle_of_isFeedbackVertexSet {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {S : Set (V₁ × V₂)}
    (hS : (G₁ □ G₂).IsFeedbackVertexSet S) {a₁ b₁ : V₁} {a₂ b₂ : V₂}
    (h₁ : G₁.Adj a₁ b₁) (h₂ : G₂.Adj a₂ b₂) :
    (a₁, a₂) ∈ S ∨ (b₁, a₂) ∈ S ∨ (b₁, b₂) ∈ S ∨ (a₁, b₂) ∈ S := by
  have e₁ : (G₁ □ G₂).Adj (a₁, a₂) (b₁, a₂) := boxProd_adj_left.mpr h₁
  have e₂ : (G₁ □ G₂).Adj (b₁, a₂) (b₁, b₂) := boxProd_adj_right.mpr h₂
  have e₃ : (G₁ □ G₂).Adj (b₁, b₂) (a₁, b₂) := boxProd_adj_left.mpr h₁.symm
  have e₄ : (G₁ □ G₂).Adj (a₁, b₂) (a₁, a₂) := boxProd_adj_right.mpr h₂.symm
  let p : (G₁ □ G₂).Walk (b₁, a₂) (a₁, a₂) := .cons e₂ (.cons e₃ (.cons e₄ .nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, h₁.ne', h₂.ne, h₂.ne']
  let c : (G₁ □ G₂).Walk (a₁, a₂) (a₁, a₂) := .cons e₁ p
  have hc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simpa [c] using hp, by simp [c, p]⟩
  obtain ⟨u, hu_supp, huS⟩ := hS.exists_mem_of_isCycle hc
  simp only [c, p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hu_supp
  rcases hu_supp with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl huS
  · exact Or.inr (Or.inl huS)
  · exact Or.inr (Or.inr (Or.inl huS))
  · exact Or.inr (Or.inr (Or.inr huS))
  · exact Or.inl huS

/-- For any finite simple graphs `G₁` and `G₂`, the decycling number of their Cartesian product
`G₁ □ G₂` is at least the product `G₁.maxMatchingSize * G₂.maxMatchingSize` of their matching
numbers. -/
theorem maxMatchingSize_mul_le_decyclingNum_boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.maxMatchingSize * G₂.maxMatchingSize ≤ (G₁ □ G₂).decyclingNum := by
  classical
  rw [le_decyclingNum_iff]
  intro S hS
  obtain ⟨M₁, hM₁, hc₁⟩ := G₁.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨M₂, hM₂, hc₂⟩ := G₂.exists_isMatchingSet_card_eq_maxMatchingSize
  let cell : Sym2 V₁ × Sym2 V₂ → Finset (V₁ × V₂) :=
    fun p ↦ (p.1.toFinset ×ˢ p.2.toFinset) ∩ S
  have hsub : (M₁ ×ˢ M₂).biUnion cell ⊆ S :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
  have hdisj :
      Set.PairwiseDisjoint ((M₁ ×ˢ M₂ : Finset (Sym2 V₁ × Sym2 V₂)) : Set _) cell := by
    rintro ⟨e₁, e₂⟩ he ⟨f₁, f₂⟩ hf hne
    rcases Finset.mem_product.mp (Finset.mem_coe.mp he) with ⟨he₁, he₂⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hf) with ⟨hf₁, hf₂⟩
    refine Finset.disjoint_left.mpr fun ⟨v₁, v₂⟩ hv₁ hv₂ ↦ hne (Prod.ext ?_ ?_)
    · exact hM₁.eq_of_mem he₁ hf₁
        (Sym2.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_inter.mp hv₁).1).1)
        (Sym2.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_inter.mp hv₂).1).1)
    · exact hM₂.eq_of_mem he₂ hf₂
        (Sym2.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_inter.mp hv₁).1).2)
        (Sym2.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_inter.mp hv₂).1).2)
  have hone : ∀ p ∈ M₁ ×ˢ M₂, 1 ≤ (cell p).card := by
    rintro ⟨e₁, e₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨he₁, he₂⟩
    have hedge₁ : e₁ ∈ G₁.edgeSet := ((G₁.isMatchingSet_iff _).mp hM₁).1 he₁
    have hedge₂ : e₂ ∈ G₂.edgeSet := ((G₂.isMatchingSet_iff _).mp hM₂).1 he₂
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hadj₁ : G₁.Adj a₁ b₁ := G₁.mem_edgeSet.mp hedge₁
        have hadj₂ : G₂.Adj a₂ b₂ := G₂.mem_edgeSet.mp hedge₂
        have hmem_prod : ∀ {x₁ : V₁} {x₂ : V₂}, x₁ ∈ s(a₁, b₁) → x₂ ∈ s(a₂, b₂) →
            (x₁, x₂) ∈ s(a₁, b₁).toFinset ×ˢ s(a₂, b₂).toFinset :=
          fun hx₁ hx₂ ↦ Finset.mem_product.mpr
            ⟨Sym2.mem_toFinset.mpr hx₁, Sym2.mem_toFinset.mpr hx₂⟩
        rcases exists_mem_boxProd_four_cycle_of_isFeedbackVertexSet hS hadj₁ hadj₂ with
            h | h | h | h
        · exact Finset.one_le_card.mpr ⟨(a₁, a₂), Finset.mem_inter.mpr
            ⟨hmem_prod (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _), h⟩⟩
        · exact Finset.one_le_card.mpr ⟨(b₁, a₂), Finset.mem_inter.mpr
            ⟨hmem_prod (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _), h⟩⟩
        · exact Finset.one_le_card.mpr ⟨(b₁, b₂), Finset.mem_inter.mpr
            ⟨hmem_prod (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _), h⟩⟩
        · exact Finset.one_le_card.mpr ⟨(a₁, b₂), Finset.mem_inter.mpr
            ⟨hmem_prod (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _), h⟩⟩
  calc G₁.maxMatchingSize * G₂.maxMatchingSize
      = M₁.card * M₂.card := by rw [← hc₁, ← hc₂]
    _ = (M₁ ×ˢ M₂).card := (Finset.card_product M₁ M₂).symm
    _ = ∑ _p ∈ M₁ ×ˢ M₂, 1 := by simp
    _ ≤ ∑ p ∈ M₁ ×ˢ M₂, (cell p).card := Finset.sum_le_sum hone
    _ = ((M₁ ×ˢ M₂).biUnion cell).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

end MatchingProductBound

/-! ### 2. Exact Matching Numbers of Small Path Graphs -/

section SmallPathMatchings

private lemma one_le_maxMatchingSize_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) : 1 ≤ G.maxMatchingSize := by
  have hM : G.IsMatchingSet (({s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [Finset.coe_singleton, isMatchingSet_singleton_iff]
    exact G.mem_edgeSet.mpr huv
  simpa using hM.card_le_maxMatchingSize

/-- The `2`-vertex path graph `pathGraph 2` has matching number `1`. -/
theorem maxMatchingSize_pathGraph_two : (pathGraph 2).maxMatchingSize = 1 := by
  have hle : 2 * (pathGraph 2).maxMatchingSize ≤ 2 := by
    simpa using two_mul_maxMatchingSize_le_card (pathGraph 2)
  have hge : 1 ≤ (pathGraph 2).maxMatchingSize :=
    one_le_maxMatchingSize_of_adj (u := (0 : Fin 2)) (v := 1) (by decide)
  omega

/-- The `3`-vertex path graph `pathGraph 3` has matching number `1`. -/
theorem maxMatchingSize_pathGraph_three : (pathGraph 3).maxMatchingSize = 1 := by
  have hle : 2 * (pathGraph 3).maxMatchingSize ≤ 3 := by
    simpa using two_mul_maxMatchingSize_le_card (pathGraph 3)
  have hge : 1 ≤ (pathGraph 3).maxMatchingSize :=
    one_le_maxMatchingSize_of_adj (u := (0 : Fin 3)) (v := 1) (by decide)
  omega

/-- The `4`-vertex path graph `pathGraph 4` has matching number `2`. -/
theorem maxMatchingSize_pathGraph_four : (pathGraph 4).maxMatchingSize = 2 := by
  have hle : 2 * (pathGraph 4).maxMatchingSize ≤ 4 := by
    simpa using two_mul_maxMatchingSize_le_card (pathGraph 4)
  let M : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}
  have hM : (pathGraph 4).IsMatchingSet (M : Set (Sym2 (Fin 4))) := by
    rw [isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> exact (pathGraph 4).mem_edgeSet.mpr (by decide)
    · intro e₁ he₁ e₂ he₂ hne
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact hne rfl
      · fin_cases v <;> simp_all
      · fin_cases v <;> simp_all
      · exact hne rfl
  have hcard : M.card = 2 := by decide
  have hge : 2 ≤ (pathGraph 4).maxMatchingSize := hcard ▸ hM.card_le_maxMatchingSize
  omega

end SmallPathMatchings

/-! ### 3. Decycling and Forest Numbers of Prisms over Trees -/

section TreePrisms

/-- The horizontal slice `C × {a}` of a vertex subset `C : Set V` at fiber coordinate `a : W`
inside a Cartesian product vertex type `V × W`. -/
def prismCoverSlice {V W : Type*} (C : Set V) (a : W) : Set (V × W) :=
  {p | p.1 ∈ C ∧ p.2 = a}

/-- Definitional expansion of `prismCoverSlice`. -/
lemma prismCoverSlice_def {V W : Type*} (C : Set V) (a : W) :
    prismCoverSlice C a = {p | p.1 ∈ C ∧ p.2 = a} := by
  unfold prismCoverSlice
  rfl

@[simp, grind =]
theorem mem_prismCoverSlice {V W : Type*} {C : Set V} {a : W} {p : V × W} :
    p ∈ prismCoverSlice C a ↔ p.1 ∈ C ∧ p.2 = a := by
  unfold prismCoverSlice
  exact Iff.rfl

private lemma fin_two_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma adj_induce_compl_prismCoverSlice_eq {V : Type*} {T : SimpleGraph V}
    {C : Set V} (hC : T.IsVertexCover C)
    {z w : ((prismCoverSlice C (0 : Fin 2))ᶜ : Set (V × Fin 2))}
    (hz : z.1.2 = 0)
    (hadj : ((T □ pathGraph 2).induce (prismCoverSlice C 0)ᶜ).Adj z w) :
    w = ⟨(z.1.1, 1), by simp⟩ := by
  rcases z with ⟨⟨v, i⟩, hz_mem⟩
  rcases w with ⟨⟨u, j⟩, hw_mem⟩
  dsimp at hz
  subst hz
  change (T □ pathGraph 2).Adj (v, 0) (u, j) at hadj
  rcases boxProd_adj.mp hadj with ⟨hTadj, hj⟩ | ⟨hPadj, hvu⟩
  · subst hj
    have hv : v ∉ C := by simpa using hz_mem
    have hu : u ∉ C := by simpa using hw_mem
    exact (hC hTadj).elim (fun h ↦ (hv h).elim) (fun h ↦ (hu h).elim)
  · subst hvu
    fin_cases j
    · exact False.elim ((pathGraph 2).loopless.irrefl 0 hPadj)
    · rfl

/-- For any tree `T` and any vertex cover `C` of `T`, deleting `prismCoverSlice C 0` from the
prism `T □ pathGraph 2` leaves an induced tree: the fiber `V × {1}` induces a copy of `T` and each
remaining vertex `(v, 0)` with `v ∉ C` is a leaf adjacent solely to `(v, 1)`. -/
theorem isTree_induce_compl_prismCoverSlice {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {C : Set V} (hC : T.IsVertexCover C) :
    ((T □ pathGraph 2).induce (prismCoverSlice C 0)ᶜ).IsTree := by
  let U : Set (V × Fin 2) := (prismCoverSlice C 0)ᶜ
  let H : SimpleGraph U := (T □ pathGraph 2).induce U
  have ⟨v₀⟩ := hT.connected.nonempty
  have : Nonempty U := ⟨⟨(v₀, 1), by simp [U]⟩⟩
  let liftOne : T →g H :=
    { toFun := fun v ↦ ⟨(v, 1), by simp [U]⟩
      map_rel' := fun {_ _} hadj ↦ boxProd_adj_left.mpr hadj }
  have hreach_one : ∀ x : U, H.Reachable x (liftOne x.1.1) := by
    rintro ⟨⟨v, i⟩, hx⟩
    fin_cases i
    · exact Adj.reachable (boxProd_adj_right.mpr (by decide : (pathGraph 2).Adj 0 1))
    · exact Reachable.refl _
  have hconn : H.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    exact (hreach_one x).trans
      ((((hT.connected x.1.1 y.1.1).some.map liftOne).reachable).trans (hreach_one y).symm)
  let L : Set U := {w | w.1.2 = 0}
  have hL_fvs : H.IsFeedbackVertexSet L := by
    rw [isFeedbackVertexSet_iff]
    let proj : H.induce Lᶜ →g T :=
      { toFun := fun x ↦ x.1.1.1
        map_rel' := by
          intro x y hadj
          have hx1 : x.1.1.2 = 1 := fin_two_eq_one_of_ne_zero x.2
          have hy1 : y.1.1.2 = 1 := fin_two_eq_one_of_ne_zero y.2
          change (T □ pathGraph 2).Adj x.1.1 y.1.1 at hadj
          rcases boxProd_adj.mp hadj with ⟨hTadj, -⟩ | ⟨hPadj, -⟩
          · exact hTadj
          · rw [hx1, hy1] at hPadj
            exact False.elim ((pathGraph 2).loopless.irrefl 1 hPadj) }
    have hproj_inj : Function.Injective proj := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hxy
        ((fin_two_eq_one_of_ne_zero x.2).trans (fin_two_eq_one_of_ne_zero y.2).symm)
    exact hT.isAcyclic.comap proj hproj_inj
  have hacyc : H.IsAcyclic := by
    classical
    rw [isAcyclic_iff_forall_not_isCycle]
    intro x c hc
    obtain ⟨z, hz_supp, hzL⟩ := hL_fvs.exists_mem_of_isCycle hc
    have hc' := hc.rotate hz_supp
    have h₁ := adj_induce_compl_prismCoverSlice_eq hC hzL
      ((c.rotate z hz_supp).adj_snd hc'.not_nil)
    have h₂ := adj_induce_compl_prismCoverSlice_eq hC hzL
      ((c.rotate z hz_supp).adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (h₁.trans h₂.symm)
  exact ⟨hconn, hacyc⟩

/-- For any tree `T` and any vertex cover `C` of `T`, the horizontal slice `prismCoverSlice C 0`
is a feedback vertex set of the prism `T □ pathGraph 2`. -/
theorem isFeedbackVertexSet_prismCoverSlice {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {C : Set V} (hC : T.IsVertexCover C) :
    (T □ pathGraph 2).IsFeedbackVertexSet (prismCoverSlice C 0) :=
  isFeedbackVertexSet_iff.mpr (isTree_induce_compl_prismCoverSlice hT hC).isAcyclic

/-- For every finite tree `T`, the decycling number of the prism `T □ pathGraph 2` equals the
maximum matching size `T.maxMatchingSize`. -/
theorem decyclingNum_boxProd_pathGraph_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T □ pathGraph 2).decyclingNum = T.maxMatchingSize := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hCcard⟩ := hT.isAcyclic.isBipartite.exists_isVertexCover_card_eq_maxMatchingSize
    let emb : V ↪ V × Fin 2 := ⟨fun v ↦ (v, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    let S : Finset (V × Fin 2) := C.map emb
    have hS_coe : (S : Set (V × Fin 2)) = prismCoverSlice (C : Set V) 0 := by
      ext ⟨v, i⟩
      rw [Finset.mem_coe, Finset.mem_map, mem_prismCoverSlice]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hv, rfl⟩
        exact ⟨v, hv, rfl⟩
    have hS_fvs : (T □ pathGraph 2).IsFeedbackVertexSet (S : Set (V × Fin 2)) := by
      rw [hS_coe]
      exact isFeedbackVertexSet_prismCoverSlice hT hC
    calc (T □ pathGraph 2).decyclingNum
        ≤ S.card := hS_fvs.decyclingNum_le_card
      _ = C.card := Finset.card_map emb
      _ = T.maxMatchingSize := hCcard
  · have hmul := maxMatchingSize_mul_le_decyclingNum_boxProd T (pathGraph 2)
    rwa [maxMatchingSize_pathGraph_two, mul_one] at hmul

private lemma pathGraph_two_eq_completeGraph : pathGraph 2 = completeGraph (Fin 2) := by
  ext u v
  fin_cases u <;> fin_cases v <;> decide

/-- For every finite tree `T`, the decycling number of the prism `T □ completeGraph (Fin 2)` equals
the maximum matching size `T.maxMatchingSize`. -/
theorem decyclingNum_boxProd_completeGraph_fin_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T □ completeGraph (Fin 2)).decyclingNum = T.maxMatchingSize := by
  rw [← pathGraph_two_eq_completeGraph, decyclingNum_boxProd_pathGraph_two hT]

/-- For every finite tree `T`, the forest number of the prism `T □ pathGraph 2` equals
`2 * Fintype.card V - T.maxMatchingSize`. -/
theorem forestNum_boxProd_pathGraph_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T □ pathGraph 2).forestNum = 2 * Fintype.card V - T.maxMatchingSize := by
  rw [(T □ pathGraph 2).forestNum_eq_card_sub_decyclingNum,
    decyclingNum_boxProd_pathGraph_two hT, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- Combined matching-product and tree-prism decycling theorem: for finite graphs `G₁` and `G₂`,
`G₁.maxMatchingSize * G₂.maxMatchingSize ≤ (G₁ □ G₂).decyclingNum`, and moreover if `T` is a
finite tree then `(T □ pathGraph 2).decyclingNum = T.maxMatchingSize`. -/
theorem decyclingNum_boxProd_matching_and_pathGraph_two
    {V₁ V₂ V : Type*} [Fintype V₁] [Fintype V₂] [Fintype V]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (T : SimpleGraph V) :
    G₁.maxMatchingSize * G₂.maxMatchingSize ≤ (G₁ □ G₂).decyclingNum ∧
      (T.IsTree → (T □ pathGraph 2).decyclingNum = T.maxMatchingSize) :=
  ⟨maxMatchingSize_mul_le_decyclingNum_boxProd G₁ G₂, decyclingNum_boxProd_pathGraph_two⟩

end TreePrisms

/-! ### 4. Exact Decycling Numbers of Small Grids -/

section SmallGrids

/-- The `2 × 2` grid `pathGraph 2 □ pathGraph 2` has decycling number `1`. -/
theorem decyclingNum_pathGraph_two_boxProd_two :
    (pathGraph 2 □ pathGraph 2).decyclingNum = 1 := by
  have hT : (pathGraph 2).IsTree := ⟨connected_pathGraph_add_one 1, isAcyclic_pathGraph 2⟩
  rw [decyclingNum_boxProd_pathGraph_two hT, maxMatchingSize_pathGraph_two]

/-- The `2 × 4` grid `pathGraph 2 □ pathGraph 4` has decycling number `2`. -/
theorem decyclingNum_pathGraph_two_boxProd_four :
    (pathGraph 2 □ pathGraph 4).decyclingNum = 2 := by
  have hT : (pathGraph 4).IsTree := ⟨connected_pathGraph_add_one 3, isAcyclic_pathGraph 4⟩
  rw [decyclingNum_congr (boxProdComm (pathGraph 2) (pathGraph 4)),
    decyclingNum_boxProd_pathGraph_two hT, maxMatchingSize_pathGraph_four]

/-- Lower bound `2 ≤ (pathGraph 2 □ pathGraph 4).decyclingNum` on the `2 × 4` grid, showing that no
at-most-singleton vertex subset can decycle `pathGraph 2 □ pathGraph 4`. -/
theorem two_le_decyclingNum_pathGraph_two_boxProd_four :
    2 ≤ (pathGraph 2 □ pathGraph 4).decyclingNum := by
  rw [decyclingNum_pathGraph_two_boxProd_four]

private def gridThreePathIdx : Fin 3 × Fin 3 → Fin 7
  | (2, 0) => 0
  | (1, 0) => 1
  | (0, 0) => 2
  | (0, 1) => 3
  | (0, 2) => 4
  | (1, 2) => 5
  | (2, 2) => 6
  | _ => 0

/-- The `3 × 3` grid `pathGraph 3 □ pathGraph 3` has decycling number `2`. -/
theorem decyclingNum_pathGraph_three_boxProd_three :
    (pathGraph 3 □ pathGraph 3).decyclingNum = 2 := by
  refine le_antisymm ?_ ?_
  · let S₂ : Finset (Fin 3 × Fin 3) := {(1, 1), (2, 1)}
    have hmap : ∀ p q : Fin 3 × Fin 3, p ∉ S₂ → q ∉ S₂ →
        ((pathGraph 3).Adj p.1 q.1 ∧ p.2 = q.2 ∨ (pathGraph 3).Adj p.2 q.2 ∧ p.1 = q.1) →
        (pathGraph 7).Adj (gridThreePathIdx p) (gridThreePathIdx q) := by decide
    have hinj : ∀ p q : Fin 3 × Fin 3, p ∉ S₂ → q ∉ S₂ →
        gridThreePathIdx p = gridThreePathIdx q → p = q := by decide
    have hS₂ : (pathGraph 3 □ pathGraph 3).IsFeedbackVertexSet (S₂ : Set (Fin 3 × Fin 3)) := by
      rw [isFeedbackVertexSet_iff]
      let g : (pathGraph 3 □ pathGraph 3).induce (S₂ : Set (Fin 3 × Fin 3))ᶜ →g pathGraph 7 :=
        { toFun := fun x ↦ gridThreePathIdx x.1
          map_rel' := fun {x y} hadj ↦
            hmap x.1 y.1 (Finset.mem_coe.not.mp x.2) (Finset.mem_coe.not.mp y.2)
              (boxProd_adj.mp hadj) }
      exact (isAcyclic_pathGraph 7).comap g fun x y hxy ↦
        Subtype.ext (hinj x.1 y.1 (Finset.mem_coe.not.mp x.2) (Finset.mem_coe.not.mp y.2) hxy)
    have hcard : S₂.card = 2 := by decide
    exact hcard ▸ hS₂.decyclingNum_le_card
  · rw [le_decyclingNum_iff]
    intro S hS
    by_contra hlt
    have hle1 : S.card ≤ 1 := by omega
    have e₁ : (pathGraph 3 □ pathGraph 3).Adj (0, 0) (1, 0) := boxProd_adj_left.mpr (by decide)
    have e₂ : (pathGraph 3 □ pathGraph 3).Adj (1, 0) (2, 0) := boxProd_adj_left.mpr (by decide)
    have e₃ : (pathGraph 3 □ pathGraph 3).Adj (2, 0) (2, 1) := boxProd_adj_right.mpr (by decide)
    have e₄ : (pathGraph 3 □ pathGraph 3).Adj (2, 1) (2, 2) := boxProd_adj_right.mpr (by decide)
    have e₅ : (pathGraph 3 □ pathGraph 3).Adj (2, 2) (1, 2) := boxProd_adj_left.mpr (by decide)
    have e₆ : (pathGraph 3 □ pathGraph 3).Adj (1, 2) (0, 2) := boxProd_adj_left.mpr (by decide)
    have e₇ : (pathGraph 3 □ pathGraph 3).Adj (0, 2) (0, 1) := boxProd_adj_right.mpr (by decide)
    have e₈ : (pathGraph 3 □ pathGraph 3).Adj (0, 1) (0, 0) := boxProd_adj_right.mpr (by decide)
    let p₈ : (pathGraph 3 □ pathGraph 3).Walk (1, 0) (0, 0) :=
      .cons e₂ (.cons e₃ (.cons e₄ (.cons e₅ (.cons e₆ (.cons e₇ (.cons e₈ .nil))))))
    have hp₈ : p₈.IsPath := by
      rw [Walk.isPath_def]
      simp [p₈]
    let c₈ : (pathGraph 3 □ pathGraph 3).Walk (0, 0) (0, 0) := .cons e₁ p₈
    have hc₈ : c₈.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      exact ⟨by simpa [c₈] using hp₈, by simp [c₈, p₈]⟩
    obtain ⟨u, hu_supp, huS⟩ := hS.exists_mem_of_isCycle hc₈
    have hu_ne : u ≠ (1, 1) := by
      rintro rfl
      simp [c₈, p₈] at hu_supp
    have h11_notMem : ((1 : Fin 3), (1 : Fin 3)) ∉ S := fun h11 ↦
      hu_ne (Finset.card_le_one.mp hle1 u (Finset.mem_coe.mp huS) (1, 1) h11)
    have htl := exists_mem_boxProd_four_cycle_of_isFeedbackVertexSet hS
      (a₁ := (0 : Fin 3)) (b₁ := 1) (a₂ := (0 : Fin 3)) (b₂ := 1) (by decide) (by decide)
    have hbr := exists_mem_boxProd_four_cycle_of_isFeedbackVertexSet hS
      (a₁ := (2 : Fin 3)) (b₁ := 1) (a₂ := (2 : Fin 3)) (b₂ := 1) (by decide) (by decide)
    have ⟨x, hxS, hx0⟩ : ∃ x ∈ S, x.1 = 0 ∨ x.2 = 0 := by
      rcases htl with h | h | h | h
      · exact ⟨(0, 0), h, Or.inl rfl⟩
      · exact ⟨(1, 0), h, Or.inr rfl⟩
      · exact (h11_notMem h).elim
      · exact ⟨(0, 1), h, Or.inl rfl⟩
    have ⟨y, hyS, hy_ne0⟩ : ∃ y ∈ S, y.1 ≠ 0 ∧ y.2 ≠ 0 := by
      rcases hbr with h | h | h | h
      · exact ⟨(2, 2), h, by decide, by decide⟩
      · exact ⟨(1, 2), h, by decide, by decide⟩
      · exact (h11_notMem h).elim
      · exact ⟨(2, 1), h, by decide, by decide⟩
    have hxy : x = y := Finset.card_le_one.mp hle1 x hxS y hyS
    subst hxy
    exact hx0.elim hy_ne0.1 hy_ne0.2

end SmallGrids

end Papers.arxiv_2501_06902
