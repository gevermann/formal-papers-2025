module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.MiddleLink

import Papers.arxiv_2501_07646.Isomorphism

/-!
# Singleton-Cell Invariance, Decreasing Conditions, and Middle-Link Monotonicity

Singleton-cell (`1`-cell) erasure invariance via `twoCellSubstructure`, decreasing combinatorial
conditions (`IsDecreasingCondition`), fold-free monotonicity of middle-link half-girth under
subpartition inclusion, unconditional monotonicity of multigraph middle-link half-girth, downward
closure of `IsValid`, and a six-cell color-merging counterexample on `Fin 6 × Fin 4` showing
sharpness of the no-fold hypothesis for simple-graph middle links, following Section 3.1 of Manisha
Garg and Igor Mineyev, *"On zero-divisors and units in group rings of torsion-free CAT(0)
groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Singleton-cell erasure invariance**:
  `Papers.arxiv_2501_07646.ProductSubstructure.twoCellSubstructure`,
  `Papers.arxiv_2501_07646.ProductSubstructure.twoCellOrientationEquiv`,
  `Papers.arxiv_2501_07646.ProductSubstructure.twoCellColorEquiv`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.twoCellMiddleLinkIso`,
  `Papers.arxiv_2501_07646.ProductSubstructure.isValid_twoCellSubstructure_iff`.
- **Decreasing conditions and restriction monotonicity**:
  `Papers.arxiv_2501_07646.IsDecreasingCondition`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.ugirth_horizAB_restrict_ge`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.hasNoFold_restrict`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.hasNoPattern_restrict`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.`
  `halfGirth_middleLink_restrict_ge_of_hasNoFold`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.multiMiddleLinkHalfGirth_restrict_ge`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsValid.mono`,
  `Papers.arxiv_2501_07646.isDecreasingCondition_isValid`.
- **Color-merging sharpness counterexample**:
  `Papers.arxiv_2501_07646.colorMergeSub`,
  `Papers.arxiv_2501_07646.colorMergeSup`,
  `Papers.arxiv_2501_07646.colorMergeSupOrientation`,
  `Papers.arxiv_2501_07646.not_halfGirth_middleLink_le_of_colorMerge`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 3.1 (Corollary 21, Definition 22, Lemma 23, lines 753--812): `IsDecreasingCondition`,
    `ugirth_horizAB_restrict_ge`, `hasNoFold_restrict`, `hasNoPattern_restrict`,
    `halfGirth_middleLink_restrict_ge_of_hasNoFold`, `multiMiddleLinkHalfGirth_restrict_ge`,
    `IsValid.mono`, `isDecreasingCondition_isOrientable`, `isDecreasingCondition_satisfiesT2`,
    `isDecreasingCondition_hasNoPattern`, `isDecreasingCondition_isValid`.

## Source discrepancies

- In Section 3.1 (Corollary 21, lines 768--773), $\mathsf{L}_1$ for
  $P \subseteq P'$ is treated as a literal subgraph of $\mathsf{L}_1'$. Adding $2$-cells can merge
  horizontal color classes, collapsing a $4$-cycle in $\mathsf{L}_1$ into an acyclic forest in the
  simple graph $\mathsf{L}_1'$ when a fold occurs (`colorMergeSub ≤ colorMergeSup` on
  `Fin 6 × Fin 4`, `halfGirth = 2` vs `⊤`). Under `O₂.HasNoFold`, the middle-link homomorphism is
  locally injective (`halfGirth_middleLink_restrict_ge_of_hasNoFold`), and
  `multiMiddleLinkHalfGirth_restrict_ge` holds unconditionally.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

private lemma egirth_le_of_prefix_isPath {W : Type*} {H : SimpleGraph W}
    {x y x₀ z : W} (hxy : H.Adj x y) (hx₀ : x₀ = x) (p : H.Walk y x₀) (q : H.Walk x₀ z)
    (hp : p.IsPath) (hloc0 : x ≠ (p.append q).getVert 1) :
    H.egirth ≤ (p.append q).length + 1 := by
  rcases p with _ | @⟨_, u, _, hyu, p₁⟩
  · exact (hxy.ne hx₀.symm).elim
  · rcases p₁ with _ | @⟨_, w₀, _, huw, p₂⟩
    · subst hx₀; exact (hloc0 q.getVert_zero.symm).elim
    · subst hx₀
      have hcy : (Walk.cons hxy (Walk.cons hyu (Walk.cons huw p₂))).IsCycle := by
        rw [Walk.cons_isCycle_iff]; refine ⟨hp, ?_⟩
        rw [Walk.edges_cons, List.mem_cons, not_or]
        have hp₁ := (Walk.cons_isPath_iff hyu (Walk.cons huw p₂)).mp hp
        have hp₂ := (Walk.cons_isPath_iff huw p₂).mp hp₁.1
        refine ⟨fun heq ↦ ?_, fun hmem ↦ hp₁.2 (Walk.snd_mem_support_of_mem_edges _ hmem)⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [hxy.ne rfl, hp₂.2 p₂.end_mem_support]
      exact hcy.egirth_le_length.trans (WithTop.coe_le_coe.mpr (by simp [Walk.length_append]))

private lemma egirth_le_length_of_not_isPath_of_nonbacktracking {W : Type*} {H : SimpleGraph W} :
    ∀ {x z : W} (w : H.Walk x z),
      (∀ k, k + 2 ≤ w.length → w.getVert k ≠ w.getVert (k + 2)) →
      ¬ w.IsPath → H.egirth ≤ w.length
  | _, _, .nil, _, hnp => (hnp .nil).elim
  | x, _, .cons hxy rest, hloc, hnp => by
    classical
    by_cases hr : rest.IsPath
    · have hx : x ∈ rest.support := by
        by_contra hnot; exact hnp ((Walk.cons_isPath_iff hxy rest).mpr ⟨hr, hnot⟩)
      have hspec := rest.take_spec hx
      have h0 : x ≠ ((rest.takeUntil x hx).append (rest.dropUntil x hx)).getVert 1 := by
        rw [hspec]; have hlen1 : 1 ≤ rest.length := by
          rcases rest with _ | _; exacts [(hxy.ne (by simpa using hx)).elim, by simp]
        exact hloc 0 (Nat.succ_le_succ hlen1)
      have heg := egirth_le_of_prefix_isPath hxy rfl (rest.takeUntil x hx) (rest.dropUntil x hx)
        (hr.takeUntil hx) h0
      rwa [hspec] at heg
    · have hloc' : ∀ k, k + 2 ≤ rest.length → rest.getVert k ≠ rest.getVert (k + 2) :=
        fun k hk ↦ hloc (k + 1) (by simpa [Nat.add_right_comm] using Nat.succ_le_succ hk)
      exact (egirth_le_length_of_not_isPath_of_nonbacktracking rest hloc' hr).trans
        (WithTop.coe_le_coe.mpr (Nat.le_succ _))

private lemma egirth_le_of_locally_inj_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hinj : ∀ ⦃x y₁ y₂ : V⦄, G.Adj x y₁ → G.Adj x y₂ → φ y₁ = φ y₂ → y₁ = y₂) :
    H.egirth ≤ G.egirth := by
  refine le_egirth.mpr fun u c hc ↦ ?_
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  let w : H.Walk (φ u) (φ u) := c.map φ
  have hnp : ¬ w.IsPath := by
    rcases hc' : c with _ | @⟨_, v, _, huv, c₁⟩
    · simp [hc'] at hlen3
    · dsimp only [w]; rw [hc', Walk.map_cons, Walk.cons_isPath_iff]
      exact fun ⟨_, hnot⟩ ↦ hnot (c₁.map φ).end_mem_support
  have hloc : ∀ k, k + 2 ≤ w.length → w.getVert k ≠ w.getVert (k + 2) := by
    intro k hk heq
    rw [Walk.length_map] at hk; rw [Walk.getVert_map, Walk.getVert_map] at heq
    have hvk := hinj (c.adj_getVert_succ (by omega)).symm (c.adj_getVert_succ (by omega)) heq
    rcases eq_or_ne k 0 with rfl | hk0
    · have hvk' : c.getVert 2 = c.getVert c.length := by
        calc c.getVert 2 = c.getVert 0 := hvk.symm
          _ = u := c.getVert_zero
          _ = c.getVert c.length := c.getVert_length.symm
      have hinjOn := hc.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ hvk'
      omega
    · have hinjOn := hc.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, hk⟩ hvk
      omega
  simpa [w] using egirth_le_length_of_not_isPath_of_nonbacktracking w hloc hnp

namespace ProductSubstructure

section TwoCellSubstructure
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Subpartition retaining all `2`-cells of `P` (erasing singleton `1`-cells and higher cells). -/
def twoCellSubstructure (P : ProductSubstructure A B) : ProductSubstructure A B where
  cells := P.cells.filter fun C ↦ C.card = 2
  pairwiseDisjoint _ hX _ hY hne :=
    P.pairwiseDisjoint (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hY).1 hne
  nonempty_of_mem _ hC := P.nonempty_of_mem (Finset.mem_filter.mp hC).1
  disjointVertex _ hC := P.disjointVertex (Finset.mem_filter.mp hC).1

lemma cells_twoCellSubstructure_def (P : ProductSubstructure A B) :
    P.twoCellSubstructure.cells = P.cells.filter fun C ↦ C.card = 2 := by rfl

@[simp, grind =] theorem cells_twoCellSubstructure (P : ProductSubstructure A B) :
    P.twoCellSubstructure.cells = P.cells.filter fun C ↦ C.card = 2 := by rfl

@[grind =] theorem mem_cells_twoCellSubstructure_iff {P : ProductSubstructure A B}
    {C : Finset (A × B)} : C ∈ P.twoCellSubstructure.cells ↔ C ∈ P.cells ∧ C.card = 2 := by
  rw [cells_twoCellSubstructure, Finset.mem_filter]

theorem twoCellSubstructure_le (P : ProductSubstructure A B) : P.twoCellSubstructure ≤ P :=
  Finset.filter_subset _ P.cells

theorem isEven_twoCellSubstructure (P : ProductSubstructure A B) : P.twoCellSubstructure.IsEven :=
  fun _ hC ↦ (P.mem_cells_twoCellSubstructure_iff.mp hC).2

theorem twoCellSubstructure_eq_self_of_isEven {P : ProductSubstructure A B} (h : P.IsEven) :
    P.twoCellSubstructure = P := by
  ext C; simp only [mem_cells_twoCellSubstructure_iff, and_iff_left_iff_imp]; exact h C

theorem card_cells_twoCellSubstructure_add_one_of_isOdd {P : ProductSubstructure A B}
    (h : P.IsOdd) : P.twoCellSubstructure.cells.card + 1 = P.cells.card := by
  classical
  obtain ⟨⟨C₀, ⟨hC₀, hc₀⟩, huniq⟩, hcards⟩ := h
  have heq : P.twoCellSubstructure.cells = P.cells.erase C₀ := by
    ext C; simp only [mem_cells_twoCellSubstructure_iff, Finset.mem_erase]
    exact ⟨fun ⟨hC, hc2⟩ ↦ ⟨fun hCC₀ ↦ by rw [hCC₀, hc₀] at hc2; omega, hC⟩,
      fun ⟨hne, hC⟩ ↦ ⟨hC, (hcards C hC).resolve_left fun hc1 ↦ hne (huniq C ⟨hC, hc1⟩)⟩⟩
  rw [heq]; exact Finset.card_erase_add_one hC₀

@[simp] theorem undirHorizGraphA_twoCellSubstructure (P : ProductSubstructure A B) :
    P.twoCellSubstructure.undirHorizGraphA = P.undirHorizGraphA := by
  ext a a'; simp only [undirHorizGraphA_adj, mem_cells_twoCellSubstructure_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨⟨hC, hc⟩, _, h1, h2, hne⟩ ↦ ⟨hC, hc, h1, h2, hne⟩,
     fun ⟨hC, hc, h1, h2, hne⟩ ↦ ⟨⟨hC, hc⟩, hc, h1, h2, hne⟩⟩

@[simp] theorem undirHorizGraphB_twoCellSubstructure (P : ProductSubstructure A B) :
    P.twoCellSubstructure.undirHorizGraphB = P.undirHorizGraphB := by
  ext b b'; simp only [undirHorizGraphB_adj, mem_cells_twoCellSubstructure_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨⟨hC, hc⟩, _, h1, h2, hne⟩ ↦ ⟨hC, hc, h1, h2, hne⟩,
     fun ⟨hC, hc, h1, h2, hne⟩ ↦ ⟨⟨hC, hc⟩, hc, h1, h2, hne⟩⟩

/-- Canonical bijection between orientations of `P.twoCellSubstructure` and orientations of `P`. -/
def twoCellOrientationEquiv (P : ProductSubstructure A B) :
    P.twoCellSubstructure.Orientation ≃ P.Orientation where
  toFun O₀ :=
    { horizA := O₀.horizA, horizB := O₀.horizB
      isOrientationA := by simpa using O₀.isOrientationA
      isOrientationB := by simpa using O₀.isOrientationB
      compat := fun C hC hc ↦ O₀.compat (Finset.mem_filter.mpr ⟨hC, hc⟩) hc }
  invFun O := O.restrict P.twoCellSubstructure_le
  left_inv O₀ := by
    ext x y
    · exact ⟨And.left, fun h ↦ ⟨h, O₀.isOrientationA.adj_of_adj h⟩⟩
    · exact ⟨And.left, fun h ↦ ⟨h, O₀.isOrientationB.adj_of_adj h⟩⟩
  right_inv O := by
    ext x y
    · change (O.horizA ⊓ P.twoCellSubstructure.undirHorizGraphA.toDigraph).Adj x y ↔
        O.horizA.Adj x y
      rw [undirHorizGraphA_twoCellSubstructure]
      exact ⟨And.left, fun h ↦ ⟨h, O.isOrientationA.adj_of_adj h⟩⟩
    · change (O.horizB ⊓ P.twoCellSubstructure.undirHorizGraphB.toDigraph).Adj x y ↔
        O.horizB.Adj x y
      rw [undirHorizGraphB_twoCellSubstructure]
      exact ⟨And.left, fun h ↦ ⟨h, O.isOrientationB.adj_of_adj h⟩⟩

lemma twoCellOrientationEquiv_symm_def (P : ProductSubstructure A B) (O : P.Orientation) :
    P.twoCellOrientationEquiv.symm O = O.restrict P.twoCellSubstructure_le := by rfl

@[simp, grind =] theorem twoCellOrientationEquiv_symm_apply (P : ProductSubstructure A B)
    (O : P.Orientation) :
    P.twoCellOrientationEquiv.symm O = O.restrict P.twoCellSubstructure_le := by rfl

@[simp] theorem restrict_twoCellSubstructure_horizA (P : ProductSubstructure A B)
    (O : P.Orientation) : (O.restrict P.twoCellSubstructure_le).horizA = O.horizA :=
  congrArg Orientation.horizA (P.twoCellOrientationEquiv.right_inv O)

@[simp] theorem restrict_twoCellSubstructure_horizB (P : ProductSubstructure A B)
    (O : P.Orientation) : (O.restrict P.twoCellSubstructure_le).horizB = O.horizB :=
  congrArg Orientation.horizB (P.twoCellOrientationEquiv.right_inv O)

/-- Canonical bijection between `P.twoCellSubstructure.HorizEdge` and `P.HorizEdge`. -/
def twoCellHorizEdgeEquiv (P : ProductSubstructure A B) :
    P.twoCellSubstructure.HorizEdge ≃ P.HorizEdge where
  toFun
    | Sum.inl ⟨e, he⟩ => Sum.inl ⟨e, P.undirHorizGraphA_twoCellSubstructure ▸ he⟩
    | Sum.inr ⟨e, he⟩ => Sum.inr ⟨e, P.undirHorizGraphB_twoCellSubstructure ▸ he⟩
  invFun
    | Sum.inl ⟨e, he⟩ => Sum.inl ⟨e, P.undirHorizGraphA_twoCellSubstructure.symm ▸ he⟩
    | Sum.inr ⟨e, he⟩ => Sum.inr ⟨e, P.undirHorizGraphB_twoCellSubstructure.symm ▸ he⟩
  left_inv := by rintro (⟨e, he⟩ | ⟨e, he⟩) <;> rfl
  right_inv := by rintro (⟨e, he⟩ | ⟨e, he⟩) <;> rfl

lemma twoCellHorizEdgeEquiv_inl_def (P : ProductSubstructure A B) (e : Sym2 A)
    (he : e ∈ P.twoCellSubstructure.undirHorizGraphA.edgeSet) :
    P.twoCellHorizEdgeEquiv (Sum.inl ⟨e, he⟩) =
      Sum.inl ⟨e, P.undirHorizGraphA_twoCellSubstructure ▸ he⟩ := by rfl

@[simp, grind =] theorem twoCellHorizEdgeEquiv_inl (P : ProductSubstructure A B) (e : Sym2 A)
    (he : e ∈ P.twoCellSubstructure.undirHorizGraphA.edgeSet) :
    P.twoCellHorizEdgeEquiv (Sum.inl ⟨e, he⟩) =
      Sum.inl ⟨e, P.undirHorizGraphA_twoCellSubstructure ▸ he⟩ := by rfl

@[simp, grind =] theorem twoCellHorizEdgeEquiv_inr (P : ProductSubstructure A B) (e : Sym2 B)
    (he : e ∈ P.twoCellSubstructure.undirHorizGraphB.edgeSet) :
    P.twoCellHorizEdgeEquiv (Sum.inr ⟨e, he⟩) =
      Sum.inr ⟨e, P.undirHorizGraphB_twoCellSubstructure ▸ he⟩ := by rfl

private lemma cellLinked_twoCell_imp (P : ProductSubstructure A B)
    {e₁ e₂ : P.twoCellSubstructure.HorizEdge} (h : P.twoCellSubstructure.CellLinked e₁ e₂) :
    P.CellLinked (P.twoCellHorizEdgeEquiv e₁) (P.twoCellHorizEdgeEquiv e₂) := by
  rw [cellLinked_def] at h ⊢
  rcases h with ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩ |
      ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩
  · exact .inl ⟨a, a', b, b', C, (mem_cells_twoCellSubstructure_iff.mp hC).1, hc, h1, h2, hne,
      rfl, rfl⟩
  · exact .inr ⟨a, a', b, b', C, (mem_cells_twoCellSubstructure_iff.mp hC).1, hc, h1, h2, hne,
      rfl, rfl⟩

private lemma cellLinked_twoCell_symm_imp (P : ProductSubstructure A B)
    {e₁ e₂ : P.HorizEdge} (h : P.CellLinked e₁ e₂) :
    P.twoCellSubstructure.CellLinked (P.twoCellHorizEdgeEquiv.symm e₁)
      (P.twoCellHorizEdgeEquiv.symm e₂) := by
  rw [cellLinked_def] at h ⊢
  rcases h with ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩ |
      ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩
  · exact .inl ⟨a, a', b, b', C, mem_cells_twoCellSubstructure_iff.mpr ⟨hC, hc⟩, hc, h1, h2, hne,
      rfl, rfl⟩
  · exact .inr ⟨a, a', b, b', C, mem_cells_twoCellSubstructure_iff.mpr ⟨hC, hc⟩, hc, h1, h2, hne,
      rfl, rfl⟩

private lemma eqvGen_twoCell {P : ProductSubstructure A B}
    {e₁ e₂ : P.twoCellSubstructure.HorizEdge}
    (h : Relation.EqvGen P.twoCellSubstructure.CellLinked e₁ e₂) :
    Relation.EqvGen P.CellLinked (P.twoCellHorizEdgeEquiv e₁) (P.twoCellHorizEdgeEquiv e₂) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (cellLinked_twoCell_imp P hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private lemma eqvGen_twoCell_symm {P : ProductSubstructure A B} {e₁ e₂ : P.HorizEdge}
    (h : Relation.EqvGen P.CellLinked e₁ e₂) :
    Relation.EqvGen P.twoCellSubstructure.CellLinked (P.twoCellHorizEdgeEquiv.symm e₁)
      (P.twoCellHorizEdgeEquiv.symm e₂) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (cellLinked_twoCell_symm_imp P hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Canonical bijection between `P.twoCellSubstructure.Color` and `P.Color`. -/
def twoCellColorEquiv (P : ProductSubstructure A B) : P.twoCellSubstructure.Color ≃ P.Color where
  toFun := Quotient.lift (fun e ↦ P.colorMap (P.twoCellHorizEdgeEquiv e))
    fun _ _ h ↦ Quotient.sound (eqvGen_twoCell h)
  invFun := Quotient.lift (fun e ↦ P.twoCellSubstructure.colorMap (P.twoCellHorizEdgeEquiv.symm e))
    fun _ _ h ↦ Quotient.sound (eqvGen_twoCell_symm h)
  left_inv c := by
    induction c using Quotient.ind with | _ e =>
    exact congrArg P.twoCellSubstructure.colorMap (by simp)
  right_inv c := by
    induction c using Quotient.ind with | _ e => exact congrArg P.colorMap (by simp)

lemma twoCellColorEquiv_colorMap_def (P : ProductSubstructure A B)
    (e : P.twoCellSubstructure.HorizEdge) :
    P.twoCellColorEquiv (P.twoCellSubstructure.colorMap e) =
      P.colorMap (P.twoCellHorizEdgeEquiv e) := by rfl

@[simp, grind =] theorem twoCellColorEquiv_colorMap (P : ProductSubstructure A B)
    (e : P.twoCellSubstructure.HorizEdge) :
    P.twoCellColorEquiv (P.twoCellSubstructure.colorMap e) =
      P.colorMap (P.twoCellHorizEdgeEquiv e) := by rfl

@[simp] theorem numColors_twoCellSubstructure (P : ProductSubstructure A B) :
    P.twoCellSubstructure.numColors = P.numColors := by
  rw [numColors_def, numColors_def]; exact Fintype.card_congr P.twoCellColorEquiv

private lemma hasIncidentArcTag_restrict_twoCell_iff {P : ProductSubstructure A B}
    (O : P.Orientation) (v w : A ⊕ B) (m : P.twoCellSubstructure.MiddleVert) :
    (O.restrict P.twoCellSubstructure_le).HasIncidentArcTag v w m ↔
      O.HasIncidentArcTag v w (P.twoCellColorEquiv m.1, m.2) := by
  rcases v with a₁ | b₁ <;> rcases w with a₂ | b₂ <;> rcases m with ⟨c, _ | _⟩
  · simp only [Orientation.hasIncidentArcTag_inl_inl_inDir, restrict_twoCellSubstructure_horizA]
    refine ⟨fun ⟨h₀, ha, hc⟩ ↦ ⟨P.undirHorizGraphA_twoCellSubstructure ▸ h₀, ha, by
        rw [← hc]; exact P.twoCellColorEquiv_colorMap (Sum.inl ⟨s(a₂, a₁), h₀⟩)⟩,
      fun ⟨h, ha, hc⟩ ↦ ⟨P.undirHorizGraphA_twoCellSubstructure.symm ▸ h, ha,
        P.twoCellColorEquiv.injective ((P.twoCellColorEquiv_colorMap _).trans
          (congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext rfl) |>.trans hc))⟩⟩
  · simp only [Orientation.hasIncidentArcTag_inl_inl_outDir, restrict_twoCellSubstructure_horizA]
    refine ⟨fun ⟨h₀, ha, hc⟩ ↦ ⟨P.undirHorizGraphA_twoCellSubstructure ▸ h₀, ha, by
        rw [← hc]; exact P.twoCellColorEquiv_colorMap (Sum.inl ⟨s(a₁, a₂), h₀⟩)⟩,
      fun ⟨h, ha, hc⟩ ↦ ⟨P.undirHorizGraphA_twoCellSubstructure.symm ▸ h, ha,
        P.twoCellColorEquiv.injective ((P.twoCellColorEquiv_colorMap _).trans
          (congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext rfl) |>.trans hc))⟩⟩
  · simp
  · simp
  · simp
  · simp
  · simp only [Orientation.hasIncidentArcTag_inr_inr_inDir, restrict_twoCellSubstructure_horizB]
    refine ⟨fun ⟨h₀, hb, hc⟩ ↦ ⟨P.undirHorizGraphB_twoCellSubstructure ▸ h₀, hb, by
        rw [← hc]; exact P.twoCellColorEquiv_colorMap (Sum.inr ⟨s(b₂, b₁), h₀⟩)⟩,
      fun ⟨h, hb, hc⟩ ↦ ⟨P.undirHorizGraphB_twoCellSubstructure.symm ▸ h, hb,
        P.twoCellColorEquiv.injective ((P.twoCellColorEquiv_colorMap _).trans
          (congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext rfl) |>.trans hc))⟩⟩
  · simp only [Orientation.hasIncidentArcTag_inr_inr_outDir, restrict_twoCellSubstructure_horizB]
    refine ⟨fun ⟨h₀, hb, hc⟩ ↦ ⟨P.undirHorizGraphB_twoCellSubstructure ▸ h₀, hb, by
        rw [← hc]; exact P.twoCellColorEquiv_colorMap (Sum.inr ⟨s(b₁, b₂), h₀⟩)⟩,
      fun ⟨h, hb, hc⟩ ↦ ⟨P.undirHorizGraphB_twoCellSubstructure.symm ▸ h, hb,
        P.twoCellColorEquiv.injective ((P.twoCellColorEquiv_colorMap _).trans
          (congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext rfl) |>.trans hc))⟩⟩

private lemma middleAdj_restrict_twoCell_iff {P : ProductSubstructure A B} (O : P.Orientation)
    (v : A ⊕ B) (m : P.twoCellSubstructure.MiddleVert) :
    (O.restrict P.twoCellSubstructure_le).MiddleAdj v m ↔
      O.MiddleAdj v (P.twoCellColorEquiv m.1, m.2) := by
  rw [(O.restrict P.twoCellSubstructure_le).middleAdj_iff_exists_arcTag,
    O.middleAdj_iff_exists_arcTag]
  exact exists_congr fun w ↦ hasIncidentArcTag_restrict_twoCell_iff O v w m

/-- Canonical middle-link graph isomorphism between `O.restrict P.twoCellSubstructure_le` and
`O`. -/
def Orientation.twoCellMiddleLinkIso {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.restrict P.twoCellSubstructure_le).middleLink ≃g O.middleLink where
  toEquiv := (Equiv.refl (A ⊕ B)).sumCongr (P.twoCellColorEquiv.prodCongr (Equiv.refl MiddleDir))
  map_rel_iff' := by
    rintro (v₁ | ⟨c₁, d₁⟩) (v₂ | ⟨c₂, d₂⟩)
    · simp
    · simpa [Prod.map_apply] using (middleAdj_restrict_twoCell_iff O v₁ (c₂, d₂)).symm
    · simpa [Prod.map_apply] using (middleAdj_restrict_twoCell_iff O v₂ (c₁, d₁)).symm
    · simp

lemma Orientation.twoCellMiddleLinkIso_toEquiv {P : ProductSubstructure A B} (O : P.Orientation) :
    O.twoCellMiddleLinkIso.toEquiv =
      (Equiv.refl (A ⊕ B)).sumCongr (P.twoCellColorEquiv.prodCongr (Equiv.refl MiddleDir)) := by
  rfl

@[simp, grind =] theorem Orientation.twoCellMiddleLinkIso_inl {P : ProductSubstructure A B}
    (O : P.Orientation) (v : A ⊕ B) : O.twoCellMiddleLinkIso (Sum.inl v) = Sum.inl v := by rfl

@[simp, grind =] theorem Orientation.twoCellMiddleLinkIso_inr {P : ProductSubstructure A B}
    (O : P.Orientation) (m : P.twoCellSubstructure.MiddleVert) :
    O.twoCellMiddleLinkIso (Sum.inr m) = Sum.inr (P.twoCellColorEquiv m.1, m.2) := by rfl

@[simp] theorem Orientation.hasNoFold_restrict_twoCellSubstructure_iff
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.restrict P.twoCellSubstructure_le).HasNoFold ↔ O.HasNoFold := by
  rw [(O.restrict P.twoCellSubstructure_le).hasNoFold_iff_arcTag_inj, O.hasNoFold_iff_arcTag_inj]
  let g := P.twoCellColorEquiv.prodCongr (Equiv.refl MiddleDir)
  refine ⟨fun hinj v w₁ w₂ m h₁ h₂ ↦ @hinj v w₁ w₂ (g.symm m)
      ((hasIncidentArcTag_restrict_twoCell_iff O v w₁ (g.symm m)).mpr (by simpa [g] using h₁))
      ((hasIncidentArcTag_restrict_twoCell_iff O v w₂ (g.symm m)).mpr (by simpa [g] using h₂)),
    fun hinj v w₁ w₂ m h₁ h₂ ↦ hinj (m := g m)
      ((hasIncidentArcTag_restrict_twoCell_iff O v w₁ m).mp h₁)
      ((hasIncidentArcTag_restrict_twoCell_iff O v w₂ m).mp h₂)⟩

@[simp] theorem Orientation.hasNoPattern_restrict_twoCellSubstructure_iff
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.restrict P.twoCellSubstructure_le).HasNoPattern ↔ O.HasNoPattern := by
  let g := P.twoCellColorEquiv.prodCongr (Equiv.refl MiddleDir)
  refine ⟨fun hnp v₁ v₂ p ⟨w₁, w₂, hw, m₁, m₂, hp, ht₁, ht₂⟩ ⟨u₁, u₂, hu, n₁, n₂, hq, hs₁, hs₂⟩ ↦
      hnp ⟨w₁, w₂, hw, g.symm m₁, g.symm m₂, rfl,
        (hasIncidentArcTag_restrict_twoCell_iff O v₁ w₁ (g.symm m₁)).mpr (by simpa [g] using ht₁),
        (hasIncidentArcTag_restrict_twoCell_iff O v₁ w₂ (g.symm m₂)).mpr (by simpa [g] using ht₂)⟩
        ⟨u₁, u₂, hu, g.symm n₁, g.symm n₂,
          by simpa using congrArg (Sym2.map g.symm) (hp.symm.trans hq),
          (hasIncidentArcTag_restrict_twoCell_iff O v₂ u₁ (g.symm n₁)).mpr (by simpa [g] using hs₁),
          (hasIncidentArcTag_restrict_twoCell_iff O v₂ u₂ (g.symm n₂)).mpr
            (by simpa [g] using hs₂)⟩,
    fun hnp v₁ v₂ p ⟨w₁, w₂, hw, m₁, m₂, hp, ht₁, ht₂⟩ ⟨u₁, u₂, hu, n₁, n₂, hq, hs₁, hs₂⟩ ↦
      hnp ⟨w₁, w₂, hw, g m₁, g m₂, rfl,
        (hasIncidentArcTag_restrict_twoCell_iff O v₁ w₁ m₁).mp ht₁,
        (hasIncidentArcTag_restrict_twoCell_iff O v₁ w₂ m₂).mp ht₂⟩
        ⟨u₁, u₂, hu, g n₁, g n₂,
          by simpa using congrArg (Sym2.map g) (hp.symm.trans hq),
          (hasIncidentArcTag_restrict_twoCell_iff O v₂ u₁ n₁).mp hs₁,
          (hasIncidentArcTag_restrict_twoCell_iff O v₂ u₂ n₂).mp hs₂⟩⟩

@[simp] theorem Orientation.hasGirthPair_restrict_twoCellSubstructure_iff
    {P : ProductSubstructure A B} (O : P.Orientation) (p q : ℕ) :
    (O.restrict P.twoCellSubstructure_le).HasGirthPair p q ↔ O.HasGirthPair p q := by
  rw [Orientation.hasGirthPair_def, Orientation.hasGirthPair_def,
    (O.restrict P.twoCellSubstructure_le).ugirth_horizAB, O.ugirth_horizAB,
    undirHorizGraphA_twoCellSubstructure, undirHorizGraphB_twoCellSubstructure,
    halfGirth_eq_of_iso O.twoCellMiddleLinkIso]

@[simp] theorem Orientation.hasTripleGirth_restrict_twoCellSubstructure_iff
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.restrict P.twoCellSubstructure_le).HasTripleGirth ↔ O.HasTripleGirth := by
  rw [Orientation.hasTripleGirth_def, Orientation.hasTripleGirth_def]
  simp only [Orientation.hasGirthPair_restrict_twoCellSubstructure_iff]

theorem isOrientable_twoCellSubstructure_iff (P : ProductSubstructure A B) :
    P.twoCellSubstructure.IsOrientable ↔ P.IsOrientable := by
  rw [isOrientable_iff, isOrientable_iff]; exact P.twoCellOrientationEquiv.nonempty_congr

theorem satisfiesT2_twoCellSubstructure_iff (P : ProductSubstructure A B) :
    P.twoCellSubstructure.SatisfiesT2 ↔ P.SatisfiesT2 := by
  rw [satisfiesT2_iff, satisfiesT2_iff]
  exact P.twoCellOrientationEquiv.symm.exists_congr_right.symm.trans
    (exists_congr fun O ↦ O.hasNoFold_restrict_twoCellSubstructure_iff)

theorem isValid_twoCellSubstructure_iff (P : ProductSubstructure A B) :
    P.twoCellSubstructure.IsValid ↔ P.IsValid := by
  rw [isValid_iff, isValid_iff]
  exact P.twoCellOrientationEquiv.symm.exists_congr_right.symm.trans
    (exists_congr fun O ↦ by simp)

end TwoCellSubstructure

end ProductSubstructure

/-- Downward-hereditary (decreasing) condition predicate on `ProductSubstructure A B`. -/
def IsDecreasingCondition {A B : Type*} [Fintype A] [Fintype B]
    (Cond : ProductSubstructure A B → Prop) : Prop :=
  ∀ ⦃P₁ P₂ : ProductSubstructure A B⦄, P₁ ≤ P₂ → Cond P₂ → Cond P₁

lemma isDecreasingCondition_def {A B : Type*} [Fintype A] [Fintype B]
    (Cond : ProductSubstructure A B → Prop) :
    IsDecreasingCondition Cond =
      ∀ ⦃P₁ P₂ : ProductSubstructure A B⦄, P₁ ≤ P₂ → Cond P₂ → Cond P₁ := by rfl

@[simp, grind =] theorem isDecreasingCondition_iff {A B : Type*} [Fintype A] [Fintype B]
    {Cond : ProductSubstructure A B → Prop} :
    IsDecreasingCondition Cond ↔
      ∀ ⦃P₁ P₂ : ProductSubstructure A B⦄, P₁ ≤ P₂ → Cond P₂ → Cond P₁ := by rfl

/-- Contrapositive formulation: failure on `P₁ ≤ P₂` propagates to failure on `P₂`. -/
theorem isDecreasingCondition_iff_not {A B : Type*} [Fintype A] [Fintype B]
    {Cond : ProductSubstructure A B → Prop} :
    IsDecreasingCondition Cond ↔
      ∀ ⦃P₁ P₂ : ProductSubstructure A B⦄, P₁ ≤ P₂ → ¬ Cond P₁ → ¬ Cond P₂ := by
  rw [isDecreasingCondition_iff]
  exact ⟨fun h _ _ hle hn h2 ↦ hn (h hle h2),
    fun h _ _ hle h2 ↦ by_contra fun hn ↦ h hle hn h2⟩

namespace ProductSubstructure

section RestrictionMonotonicity
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Inclusion of horizontal edges along `hle : P₁ ≤ P₂`. -/
def horizEdgeIncl {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂) :
    P₁.HorizEdge → P₂.HorizEdge
  | Sum.inl ⟨e, he⟩ => Sum.inl ⟨e, edgeSet_mono (undirHorizGraphA_mono hle) he⟩
  | Sum.inr ⟨e, he⟩ => Sum.inr ⟨e, edgeSet_mono (undirHorizGraphB_mono hle) he⟩

lemma horizEdgeIncl_inl_def {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂) (e : Sym2 A)
    (he : e ∈ P₁.undirHorizGraphA.edgeSet) :
    horizEdgeIncl hle (Sum.inl ⟨e, he⟩) =
      Sum.inl ⟨e, edgeSet_mono (undirHorizGraphA_mono hle) he⟩ := by rfl

@[simp, grind =] theorem horizEdgeIncl_inl {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (e : Sym2 A) (he : e ∈ P₁.undirHorizGraphA.edgeSet) :
    horizEdgeIncl hle (Sum.inl ⟨e, he⟩) =
      Sum.inl ⟨e, edgeSet_mono (undirHorizGraphA_mono hle) he⟩ := by rfl

@[simp, grind =] theorem horizEdgeIncl_inr {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (e : Sym2 B) (he : e ∈ P₁.undirHorizGraphB.edgeSet) :
    horizEdgeIncl hle (Sum.inr ⟨e, he⟩) =
      Sum.inr ⟨e, edgeSet_mono (undirHorizGraphB_mono hle) he⟩ := by rfl

private lemma cellLinked_horizEdgeIncl {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    {e₁ e₂ : P₁.HorizEdge} (h : P₁.CellLinked e₁ e₂) :
    P₂.CellLinked (horizEdgeIncl hle e₁) (horizEdgeIncl hle e₂) := by
  rw [cellLinked_def] at h ⊢
  rcases h with ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩ |
      ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩
  · exact .inl ⟨a, a', b, b', C, hle hC, hc, h1, h2, hne, rfl, rfl⟩
  · exact .inr ⟨a, a', b, b', C, hle hC, hc, h1, h2, hne, rfl, rfl⟩

private lemma eqvGen_horizEdgeIncl {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    {e₁ e₂ : P₁.HorizEdge} (h : Relation.EqvGen P₁.CellLinked e₁ e₂) :
    Relation.EqvGen P₂.CellLinked (horizEdgeIncl hle e₁) (horizEdgeIncl hle e₂) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (cellLinked_horizEdgeIncl hle hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Canonical quotient map `P₁.Color → P₂.Color` induced by `hle : P₁ ≤ P₂`. -/
def colorMapOfLE {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂) : P₁.Color → P₂.Color :=
  Quotient.lift (fun e ↦ P₂.colorMap (horizEdgeIncl hle e))
    fun _ _ h ↦ Quotient.sound (eqvGen_horizEdgeIncl hle h)

lemma colorMapOfLE_colorMap_def {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (e : P₁.HorizEdge) :
    colorMapOfLE hle (P₁.colorMap e) = P₂.colorMap (horizEdgeIncl hle e) := by rfl

@[simp, grind =] theorem colorMapOfLE_colorMap {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (e : P₁.HorizEdge) :
    colorMapOfLE hle (P₁.colorMap e) = P₂.colorMap (horizEdgeIncl hle e) := by rfl

private lemma hasIncidentArcTag_restrict_imp {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (O₂ : P₂.Orientation) {v w : A ⊕ B} {m : P₁.MiddleVert}
    (ht : (O₂.restrict hle).HasIncidentArcTag v w m) :
    O₂.HasIncidentArcTag v w (colorMapOfLE hle m.1, m.2) := by
  rcases v with a₁ | b₁ <;> rcases w with a₂ | b₂ <;> rcases m with ⟨c, _ | _⟩
  · rcases ht with ⟨h, ha, rfl⟩
    exact ⟨undirHorizGraphA_mono hle h, O₂.restrict_horizA_le hle ha, rfl⟩
  · rcases ht with ⟨h, ha, rfl⟩
    exact ⟨undirHorizGraphA_mono hle h, O₂.restrict_horizA_le hle ha, rfl⟩
  · exact ht.elim
  · exact ht.elim
  · exact ht.elim
  · exact ht.elim
  · rcases ht with ⟨h, hb, rfl⟩
    exact ⟨undirHorizGraphB_mono hle h, O₂.restrict_horizB_le hle hb, rfl⟩
  · rcases ht with ⟨h, hb, rfl⟩
    exact ⟨undirHorizGraphB_mono hle h, O₂.restrict_horizB_le hle hb, rfl⟩

/-- Underlying horizontal extended girth is antitone under `P₁ ≤ P₂`. -/
theorem Orientation.ugirth_horizAB_restrict_ge {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (O₂ : P₂.Orientation) : ugirth O₂.horizAB ≤ ugirth (O₂.restrict hle).horizAB := by
  rw [O₂.ugirth_horizAB, (O₂.restrict hle).ugirth_horizAB]
  exact min_le_min (egirth_anti (undirHorizGraphA_mono hle))
    (egirth_anti (undirHorizGraphB_mono hle))

/-- Restriction along `P₁ ≤ P₂` preserves `HasNoFold`. -/
theorem Orientation.hasNoFold_restrict {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    {O₂ : P₂.Orientation} (hf : O₂.HasNoFold) : (O₂.restrict hle).HasNoFold := by
  rw [(O₂.restrict hle).hasNoFold_iff_arcTag_inj]; intro v w₁ w₂ m h₁ h₂
  exact O₂.hasNoFold_iff_arcTag_inj.mp hf (hasIncidentArcTag_restrict_imp hle O₂ h₁)
    (hasIncidentArcTag_restrict_imp hle O₂ h₂)

/-- Restriction along `P₁ ≤ P₂` preserves `HasNoPattern`. -/
theorem Orientation.hasNoPattern_restrict {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    {O₂ : P₂.Orientation} (hnp : O₂.HasNoPattern) : (O₂.restrict hle).HasNoPattern := by
  intro v₁ v₂ p ⟨w₁, w₂, hw, m₁, m₂, hp, ht₁, ht₂⟩ ⟨u₁, u₂, hu, n₁, n₂, hq, hs₁, hs₂⟩
  let g : P₁.MiddleVert → P₂.MiddleVert := Prod.map (colorMapOfLE hle) id
  exact hnp ⟨w₁, w₂, hw, g m₁, g m₂, rfl,
      hasIncidentArcTag_restrict_imp hle O₂ ht₁, hasIncidentArcTag_restrict_imp hle O₂ ht₂⟩
    ⟨u₁, u₂, hu, g n₁, g n₂, by simpa using congrArg (Sym2.map g) (hp.symm.trans hq),
      hasIncidentArcTag_restrict_imp hle O₂ hs₁, hasIncidentArcTag_restrict_imp hle O₂ hs₂⟩

/-- Canonical graph homomorphism `(O₂.restrict hle).middleLink →g O₂.middleLink`. -/
def Orientation.middleLinkHomOfLE {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (O₂ : P₂.Orientation) : (O₂.restrict hle).middleLink →g O₂.middleLink where
  toFun := Sum.map id (Prod.map (colorMapOfLE hle) id)
  map_rel' := by
    rintro (v₁ | m₁) (v₂ | m₂) hadj
    · exact hadj.elim
    · simp only [Sum.map_inl, id_eq, Sum.map_inr, middleLink_adj_inl_inr,
        middleAdj_iff_exists_arcTag] at hadj ⊢
      exact hadj.imp fun _ ↦ hasIncidentArcTag_restrict_imp hle O₂
    · simp only [Sum.map_inr, id_eq, Sum.map_inl, middleLink_adj_inr_inl,
        middleAdj_iff_exists_arcTag] at hadj ⊢
      exact hadj.imp fun _ ↦ hasIncidentArcTag_restrict_imp hle O₂
    · exact hadj.elim

lemma Orientation.middleLinkHomOfLE_def {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (O₂ : P₂.Orientation) (x : (A ⊕ B) ⊕ P₁.MiddleVert) :
    O₂.middleLinkHomOfLE hle x = Sum.map id (Prod.map (colorMapOfLE hle) id) x := by rfl

@[simp, grind =] theorem Orientation.middleLinkHomOfLE_inl {P₁ P₂ : ProductSubstructure A B}
    (hle : P₁ ≤ P₂) (O₂ : P₂.Orientation) (v : A ⊕ B) :
    O₂.middleLinkHomOfLE hle (Sum.inl v) = Sum.inl v := by rfl

@[simp, grind =] theorem Orientation.middleLinkHomOfLE_inr {P₁ P₂ : ProductSubstructure A B}
    (hle : P₁ ≤ P₂) (O₂ : P₂.Orientation) (m : P₁.MiddleVert) :
    O₂.middleLinkHomOfLE hle (Sum.inr m) = Sum.inr (colorMapOfLE hle m.1, m.2) := by rfl

/-- Under `O₂.HasNoFold`, middle-link extended girth is antitone under `P₁ ≤ P₂`. -/
theorem Orientation.egirth_middleLink_restrict_ge_of_hasNoFold {P₁ P₂ : ProductSubstructure A B}
    (hle : P₁ ≤ P₂) {O₂ : P₂.Orientation} (hf : O₂.HasNoFold) :
    O₂.middleLink.egirth ≤ (O₂.restrict hle).middleLink.egirth := by
  refine egirth_le_of_locally_inj_hom (O₂.middleLinkHomOfLE hle) ?_
  rintro (v | m) (v₁ | m₁) (v₂ | m₂) h₁ h₂ heq
  · exact h₁.elim
  · exact h₁.elim
  · exact h₂.elim
  · simp only [middleLinkHomOfLE_inr, Sum.inr.injEq] at heq
    simp only [middleLink_adj_inl_inr, middleAdj_iff_exists_arcTag] at h₁ h₂
    obtain ⟨w₁, ht₁⟩ := h₁; obtain ⟨w₂, ht₂⟩ := h₂
    refine congrArg Sum.inr (by_contra fun hm ↦ ?_)
    have hw_ne := (O₂.restrict hle).ne_of_hasIncidentArcTag_ne hm ht₁ ht₂
    have ht₁' := hasIncidentArcTag_restrict_imp hle O₂ ht₁
    rw [heq] at ht₁'
    exact hw_ne (O₂.hasNoFold_iff_arcTag_inj.mp hf ht₁' (hasIncidentArcTag_restrict_imp hle O₂ ht₂))
  · simp only [middleLinkHomOfLE_inl, Sum.inl.injEq] at heq; exact congrArg Sum.inl heq
  · exact h₂.elim
  · exact h₁.elim
  · exact h₁.elim

/-- Under `O₂.HasNoFold`, middle-link extended half-girth is antitone under `P₁ ≤ P₂`. -/
theorem Orientation.halfGirth_middleLink_restrict_ge_of_hasNoFold
    {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂) {O₂ : P₂.Orientation} (hf : O₂.HasNoFold) :
    halfGirth O₂.middleLink ≤ halfGirth (O₂.restrict hle).middleLink := by
  rw [halfGirth_def, halfGirth_def]
  exact ENNReal.div_le_div_right
    (ENat.toENNReal_mono (O₂.egirth_middleLink_restrict_ge_of_hasNoFold hle hf)) 2

/-- Multigraph middle-link extended half-girth is unconditionally antitone under `P₁ ≤ P₂`. -/
theorem Orientation.multiMiddleLinkHalfGirth_restrict_ge {P₁ P₂ : ProductSubstructure A B}
    (hle : P₁ ≤ P₂) (O₂ : P₂.Orientation) :
    O₂.multiMiddleLinkHalfGirth ≤ (O₂.restrict hle).multiMiddleLinkHalfGirth := by
  classical
  rw [O₂.multiMiddleLinkHalfGirth_def, (O₂.restrict hle).multiMiddleLinkHalfGirth_def]
  by_cases hf : O₂.HasNoFold
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hf).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (O₂.hasNoFold_restrict hle hf)).elim]
    exact O₂.halfGirth_middleLink_restrict_ge_of_hasNoFold hle hf
  · rw [ite_eq_right_iff.mpr fun h ↦ (hf h).elim]; split_ifs
    · simpa using (natCast_le_halfGirth_iff (G := (O₂.restrict hle).middleLink) (n := 1)).mpr
        ((by decide : ((2 * 1 : ℕ) : ℕ∞) ≤ 3).trans three_le_egirth)
    · exact le_rfl

/-- Under `O₂.HasNoFold`, `HasGirthPair p q` is downward closed along `P₁ ≤ P₂`. -/
theorem Orientation.hasGirthPair_restrict_of_hasNoFold {P₁ P₂ : ProductSubstructure A B}
    (hle : P₁ ≤ P₂) {O₂ : P₂.Orientation} (hf : O₂.HasNoFold) {p q : ℕ}
    (hgp : O₂.HasGirthPair p q) : (O₂.restrict hle).HasGirthPair p q :=
  ⟨hgp.1.trans (O₂.ugirth_horizAB_restrict_ge hle),
   hgp.2.trans (O₂.halfGirth_middleLink_restrict_ge_of_hasNoFold hle hf)⟩

/-- Under `O₂.HasNoFold`, `HasTripleGirth` is downward closed along `P₁ ≤ P₂`. -/
theorem Orientation.hasTripleGirth_restrict_of_hasNoFold {P₁ P₂ : ProductSubstructure A B}
    (hle : P₁ ≤ P₂) {O₂ : P₂.Orientation} (hf : O₂.HasNoFold) (htg : O₂.HasTripleGirth) :
    (O₂.restrict hle).HasTripleGirth :=
  htg.imp (O₂.hasGirthPair_restrict_of_hasNoFold hle hf) fun h ↦
    h.imp (O₂.hasGirthPair_restrict_of_hasNoFold hle hf)
      (O₂.hasGirthPair_restrict_of_hasNoFold hle hf)

/-- Product-substructure validity is downward closed under `P₁ ≤ P₂`. -/
theorem IsValid.mono {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂) (h : P₂.IsValid) :
    P₁.IsValid := by
  rcases h with ⟨O₂, hf, hnp, htg⟩
  exact ⟨O₂.restrict hle, O₂.hasNoFold_restrict hle hf, O₂.hasNoPattern_restrict hle hnp,
    O₂.hasTripleGirth_restrict_of_hasNoFold hle hf htg⟩

/-- Every bipartite middle-link simple graph has extended girth at least `4`. -/
theorem Orientation.four_le_egirth_middleLink {P : ProductSubstructure A B} (O : P.Orientation) :
    (4 : ℕ∞) ≤ O.middleLink.egirth := by
  refine le_egirth.mpr fun x w hw ↦ ?_
  have h3 := hw.three_le_length
  suffices hne : w.length ≠ 3 by
    have h4 : 4 ≤ w.length := by omega
    exact_mod_cast h4
  intro hlen
  rcases w with _ | @⟨_, u₁, _, h01, _ | @⟨_, u₂, _, h12, _ | @⟨_, _, _, h23, w₄⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rcases w₄ with _ | _
    · rcases x with v₀ | m₀ <;> rcases u₁ with v₁ | m₁ <;> rcases u₂ with v₂ | m₂ <;>
        first | exact h01.elim | exact h12.elim | exact h23.elim
    · simp at hlen

end RestrictionMonotonicity

end ProductSubstructure

/-- Orientability is a decreasing condition on product substructures. -/
theorem isDecreasingCondition_isOrientable {A B : Type*} [Fintype A] [Fintype B] :
    IsDecreasingCondition (A := A) (B := B) ProductSubstructure.IsOrientable :=
  fun _ _ hle h ↦ h.mono hle

/-- Existence of a fold-free orientation (`SatisfiesT2`) is a decreasing condition. -/
theorem isDecreasingCondition_satisfiesT2 {A B : Type*} [Fintype A] [Fintype B] :
    IsDecreasingCondition (A := A) (B := B) ProductSubstructure.SatisfiesT2 :=
  fun _ _ hle ⟨O₂, hf⟩ ↦ ⟨O₂.restrict hle, O₂.hasNoFold_restrict hle hf⟩

/-- Existence of a fold-free pattern-free orientation is a decreasing condition. -/
theorem isDecreasingCondition_hasNoPattern {A B : Type*} [Fintype A] [Fintype B] :
    IsDecreasingCondition (fun P : ProductSubstructure A B ↦
      ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern) :=
  fun _ _ hle ⟨O₂, hf, hnp⟩ ↦
    ⟨O₂.restrict hle, O₂.hasNoFold_restrict hle hf, O₂.hasNoPattern_restrict hle hnp⟩

/-- Validity (`IsValid`) is a decreasing condition on product substructures. -/
theorem isDecreasingCondition_isValid {A B : Type*} [Fintype A] [Fintype B] :
    IsDecreasingCondition (A := A) (B := B) ProductSubstructure.IsValid :=
  fun _ _ hle h ↦ h.mono hle

section ColorMergeCounterexample

/-- Five-cell even product substructure on `Fin 6 × Fin 4` with two distinct horizontal colors and
a middle-link `4`-cycle (`halfGirth = 2`). -/
def colorMergeSub : ProductSubstructure (Fin 6) (Fin 4) where
  cells := {{(0, 0), (1, 1)}, {(2, 0), (3, 1)}, {(4, 0), (5, 1)},
    {(0, 2), (3, 3)}, {(2, 2), (1, 3)}}
  pairwiseDisjoint X hX Y hY hne := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl | rfl | rfl | rfl <;>
      rcases hY with rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> simp
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Six-cell even product substructure on `Fin 6 × Fin 4` adding `{(4, 2), (5, 3)}` to
`colorMergeSub`, merging the two color classes into one and collapsing the simple-graph middle link
into an acyclic forest (`halfGirth = ⊤`). -/
def colorMergeSup : ProductSubstructure (Fin 6) (Fin 4) where
  cells := {{(4, 2), (5, 3)}, {(0, 0), (1, 1)}, {(2, 0), (3, 1)}, {(4, 0), (5, 1)},
    {(0, 2), (3, 3)}, {(2, 2), (1, 3)}}
  pairwiseDisjoint X hX Y hY hne := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hY with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma cells_colorMergeSub_def :
    colorMergeSub.cells = {{(0, 0), (1, 1)}, {(2, 0), (3, 1)}, {(4, 0), (5, 1)},
      {(0, 2), (3, 3)}, {(2, 2), (1, 3)}} := by rfl

lemma cells_colorMergeSup_def :
    colorMergeSup.cells = {{(4, 2), (5, 3)}, {(0, 0), (1, 1)}, {(2, 0), (3, 1)}, {(4, 0), (5, 1)},
      {(0, 2), (3, 3)}, {(2, 2), (1, 3)}} := by rfl

/-- Subpartition inclusion `colorMergeSub ≤ colorMergeSup`. -/
theorem colorMergeSub_le_colorMergeSup : colorMergeSub ≤ colorMergeSup := by
  rw [ProductSubstructure.le_iff_cells_subset, cells_colorMergeSub_def, cells_colorMergeSup_def]
  decide

theorem isEven_colorMergeSub : colorMergeSub.IsEven := by
  rw [ProductSubstructure.isEven_iff, cells_colorMergeSub_def]; intro C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl <;> decide

theorem isEven_colorMergeSup : colorMergeSup.IsEven := by
  rw [ProductSubstructure.isEven_iff, cells_colorMergeSup_def]; intro C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma undirHorizGraphA_colorMergeSub_iff (a a' : Fin 6) :
    colorMergeSub.undirHorizGraphA.Adj a a' ↔
      s(a, a') = s(0, 1) ∨ s(a, a') = s(2, 3) ∨ s(a, a') = s(4, 5) ∨
        s(a, a') = s(0, 3) ∨ s(a, a') = s(2, 1) := by
  constructor
  · rintro ⟨b, b', C, hC, _, h1, h2, hne⟩; rw [cells_colorMergeSub_def] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide
  · have hm1 : ({(0, 0), (1, 1)} : Finset (Fin 6 × Fin 4)) ∈ colorMergeSub.cells := by
      rw [cells_colorMergeSub_def]; simp
    have hm2 : ({(2, 0), (3, 1)} : Finset (Fin 6 × Fin 4)) ∈ colorMergeSub.cells := by
      rw [cells_colorMergeSub_def]; simp
    have hm3 : ({(4, 0), (5, 1)} : Finset (Fin 6 × Fin 4)) ∈ colorMergeSub.cells := by
      rw [cells_colorMergeSub_def]; simp
    have hm4 : ({(0, 2), (3, 3)} : Finset (Fin 6 × Fin 4)) ∈ colorMergeSub.cells := by
      rw [cells_colorMergeSub_def]; simp
    have hm5 : ({(2, 2), (1, 3)} : Finset (Fin 6 × Fin 4)) ∈ colorMergeSub.cells := by
      rw [cells_colorMergeSub_def]; simp
    rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 1, _, hm1, by decide, by simp, by simp, by decide⟩
    · exact ⟨1, 0, _, hm1, by decide, by simp, by simp, by decide⟩
    · exact ⟨0, 1, _, hm2, by decide, by simp, by simp, by decide⟩
    · exact ⟨1, 0, _, hm2, by decide, by simp, by simp, by decide⟩
    · exact ⟨0, 1, _, hm3, by decide, by simp, by simp, by decide⟩
    · exact ⟨1, 0, _, hm3, by decide, by simp, by simp, by decide⟩
    · exact ⟨2, 3, _, hm4, by decide, by simp, by simp, by decide⟩
    · exact ⟨3, 2, _, hm4, by decide, by simp, by simp, by decide⟩
    · exact ⟨2, 3, _, hm5, by decide, by simp, by simp, by decide⟩
    · exact ⟨3, 2, _, hm5, by decide, by simp, by simp, by decide⟩

private lemma undirHorizGraphA_colorMergeSup_iff (a a' : Fin 6) :
    colorMergeSup.undirHorizGraphA.Adj a a' ↔
      s(a, a') = s(0, 1) ∨ s(a, a') = s(2, 3) ∨ s(a, a') = s(4, 5) ∨
        s(a, a') = s(0, 3) ∨ s(a, a') = s(2, 1) := by
  refine ⟨?_, fun h ↦ ProductSubstructure.undirHorizGraphA_mono colorMergeSub_le_colorMergeSup
    ((undirHorizGraphA_colorMergeSub_iff a a').mpr h)⟩
  rintro ⟨b, b', C, hC, _, h1, h2, hne⟩; rw [cells_colorMergeSup_def] at hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide

private lemma undirHorizGraphB_colorMergeSub_iff (b b' : Fin 4) :
    colorMergeSub.undirHorizGraphB.Adj b b' ↔ s(b, b') = s(0, 1) ∨ s(b, b') = s(2, 3) := by
  constructor
  · rintro ⟨a, a', C, hC, _, h1, h2, hne⟩; rw [cells_colorMergeSub_def] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide
  · have hm1 : ({(0, 0), (1, 1)} : Finset (Fin 6 × Fin 4)) ∈ colorMergeSub.cells := by
      rw [cells_colorMergeSub_def]; simp
    have hm4 : ({(0, 2), (3, 3)} : Finset (Fin 6 × Fin 4)) ∈ colorMergeSub.cells := by
      rw [cells_colorMergeSub_def]; simp
    rintro (h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 1, _, hm1, by decide, by simp, by simp, by decide⟩
    · exact ⟨1, 0, _, hm1, by decide, by simp, by simp, by decide⟩
    · exact ⟨0, 3, _, hm4, by decide, by simp, by simp, by decide⟩
    · exact ⟨3, 0, _, hm4, by decide, by simp, by simp, by decide⟩

private lemma undirHorizGraphB_colorMergeSup_iff (b b' : Fin 4) :
    colorMergeSup.undirHorizGraphB.Adj b b' ↔ s(b, b') = s(0, 1) ∨ s(b, b') = s(2, 3) := by
  refine ⟨?_, fun h ↦ ProductSubstructure.undirHorizGraphB_mono colorMergeSub_le_colorMergeSup
    ((undirHorizGraphB_colorMergeSub_iff b b').mpr h)⟩
  rintro ⟨a, a', C, hC, _, h1, h2, hne⟩; rw [cells_colorMergeSup_def] at hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide

/-- Forward bipartite orientation of `colorMergeSup` directing `{0, 2, 4} → {1, 3, 5}` on `Fin 6`
and `{0, 2} → {1, 3}` on `Fin 4`. -/
def colorMergeSupOrientation : colorMergeSup.Orientation where
  horizA := ⟨fun a a' ↦
    (a = 0 ∧ a' = 1) ∨ (a = 2 ∧ a' = 3) ∨ (a = 4 ∧ a' = 5) ∨ (a = 0 ∧ a' = 3) ∨ (a = 2 ∧ a' = 1)⟩
  horizB := ⟨fun b b' ↦ (b = 0 ∧ b' = 1) ∨ (b = 2 ∧ b' = 3)⟩
  isOrientationA := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
    · ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]; decide +revert
    · ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj,
        undirHorizGraphA_colorMergeSup_iff, Sym2.eq_iff]; decide +revert
  isOrientationB := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
    · ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]; decide +revert
    · ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj,
        undirHorizGraphB_colorMergeSup_iff, Sym2.eq_iff]; decide +revert
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [cells_colorMergeSup_def] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact (hne rfl).elim | simp

@[simp] theorem colorMergeSupOrientation_horizA_adj (a a' : Fin 6) :
    colorMergeSupOrientation.horizA.Adj a a' ↔
      (a = 0 ∧ a' = 1) ∨ (a = 2 ∧ a' = 3) ∨ (a = 4 ∧ a' = 5) ∨
        (a = 0 ∧ a' = 3) ∨ (a = 2 ∧ a' = 1) := by rfl

@[simp] theorem colorMergeSupOrientation_horizB_adj (b b' : Fin 4) :
    colorMergeSupOrientation.horizB.Adj b b' ↔ (b = 0 ∧ b' = 1) ∨ (b = 2 ∧ b' = 3) := by rfl

private lemma subsingleton_color_colorMergeSup : Subsingleton colorMergeSup.Color := by
  let P := colorMergeSup
  have h01A : P.undirHorizGraphA.Adj 0 1 := (undirHorizGraphA_colorMergeSup_iff 0 1).mpr (by simp)
  have h23A : P.undirHorizGraphA.Adj 2 3 := (undirHorizGraphA_colorMergeSup_iff 2 3).mpr (by simp)
  have h45A : P.undirHorizGraphA.Adj 4 5 := (undirHorizGraphA_colorMergeSup_iff 4 5).mpr (by simp)
  have h03A : P.undirHorizGraphA.Adj 0 3 := (undirHorizGraphA_colorMergeSup_iff 0 3).mpr (by simp)
  have h21A : P.undirHorizGraphA.Adj 2 1 := (undirHorizGraphA_colorMergeSup_iff 2 1).mpr (by simp)
  have h01B : P.undirHorizGraphB.Adj 0 1 := (undirHorizGraphB_colorMergeSup_iff 0 1).mpr (by simp)
  have h23B : P.undirHorizGraphB.Adj 2 3 := (undirHorizGraphB_colorMergeSup_iff 2 3).mpr (by simp)
  have hc1 : P.colorMap (Sum.inl ⟨s(0, 1), h01A⟩) = P.colorMap (Sum.inr ⟨s(0, 1), h01B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(0, 0), (1, 1)})
      (by rw [cells_colorMergeSup_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc2 : P.colorMap (Sum.inl ⟨s(2, 3), h23A⟩) = P.colorMap (Sum.inr ⟨s(0, 1), h01B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(2, 0), (3, 1)})
      (by rw [cells_colorMergeSup_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc3 : P.colorMap (Sum.inl ⟨s(4, 5), h45A⟩) = P.colorMap (Sum.inr ⟨s(0, 1), h01B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(4, 0), (5, 1)})
      (by rw [cells_colorMergeSup_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc6 : P.colorMap (Sum.inl ⟨s(4, 5), h45A⟩) = P.colorMap (Sum.inr ⟨s(2, 3), h23B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(4, 2), (5, 3)})
      (by rw [cells_colorMergeSup_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc4 : P.colorMap (Sum.inl ⟨s(0, 3), h03A⟩) = P.colorMap (Sum.inr ⟨s(2, 3), h23B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(0, 2), (3, 3)})
      (by rw [cells_colorMergeSup_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc5 : P.colorMap (Sum.inl ⟨s(2, 1), h21A⟩) = P.colorMap (Sum.inr ⟨s(2, 3), h23B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(2, 2), (1, 3)})
      (by rw [cells_colorMergeSup_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hB23 : P.colorMap (Sum.inr ⟨s(2, 3), h23B⟩) = P.colorMap (Sum.inl ⟨s(0, 1), h01A⟩) :=
    hc6.symm.trans (hc3.trans hc1.symm)
  have hall : ∀ e : P.HorizEdge, P.colorMap e = P.colorMap (Sum.inl ⟨s(0, 1), h01A⟩) := by
    rintro (⟨eA, heA⟩ | ⟨eB, heB⟩)
    · induction eA using Sym2.ind with | h x y =>
      rcases (undirHorizGraphA_colorMergeSup_iff x y).mp heA with h | h | h | h | h
      · exact congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext h)
      · exact (congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext h)).trans (hc2.trans hc1.symm)
      · exact (congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext h)).trans (hc3.trans hc1.symm)
      · exact (congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext h)).trans (hc4.trans hB23)
      · exact (congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext h)).trans (hc5.trans hB23)
    · induction eB using Sym2.ind with | h x y =>
      rcases (undirHorizGraphB_colorMergeSup_iff x y).mp heB with h | h
      · exact (congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext h)).trans hc1.symm
      · exact (congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext h)).trans hB23
  refine ⟨fun c₁ c₂ ↦ ?_⟩; induction c₁ using Quotient.ind with | _ e₁ =>
  induction c₂ using Quotient.ind with | _ e₂ => exact (hall e₁).trans (hall e₂).symm

/-- Extended half-girth of the simple-graph middle link of `colorMergeSupOrientation` is `⊤`. -/
theorem halfGirth_middleLink_colorMergeSup :
    halfGirth colorMergeSupOrientation.middleLink = ⊤ := by
  have hsub := subsingleton_color_colorMergeSup
  have heg : colorMergeSupOrientation.middleLink.egirth = ⊤ := by
    refine egirth_eq_top_of_bipartite_unique _
      (fun x ↦ match x with | Sum.inl _ => false | Sum.inr _ => true)
      (by rintro (v₁ | m₁) (v₂ | m₂) h <;> simp at h ⊢) ?_
    rintro (v | _) (v₁ | ⟨c₁, d₁⟩) (v₂ | ⟨c₂, d₂⟩) hfalse h₁ h₂
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · refine congrArg Sum.inr (Prod.ext (hsub.elim c₁ c₂) ?_)
      rcases v with a | b <;> cases d₁ <;> cases d₂ <;>
        simp only [ProductSubstructure.Orientation.middleLink_adj_inl_inr,
          ProductSubstructure.Orientation.middleAdj_inl_outDir,
          ProductSubstructure.Orientation.middleAdj_inl_inDir,
          ProductSubstructure.Orientation.middleAdj_inr_outDir,
          ProductSubstructure.Orientation.middleAdj_inr_inDir,
          colorMergeSupOrientation_horizA_adj, colorMergeSupOrientation_horizB_adj] at h₁ h₂
      · rfl
      · obtain ⟨a₁, _, ha₁, _⟩ := h₁; obtain ⟨a₂, _, ha₂, _⟩ := h₂
        rcases ha₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases ha₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      · obtain ⟨a₁, _, ha₁, _⟩ := h₁; obtain ⟨a₂, _, ha₂, _⟩ := h₂
        rcases ha₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases ha₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      · rfl
      · rfl
      · obtain ⟨b₁, _, hb₁, _⟩ := h₁; obtain ⟨b₂, _, hb₂, _⟩ := h₂
        rcases hb₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases hb₁ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      · obtain ⟨b₁, _, hb₁, _⟩ := h₁; obtain ⟨b₂, _, hb₂, _⟩ := h₂
        rcases hb₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases hb₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      · rfl
    all_goals exact Bool.noConfusion hfalse
  rw [halfGirth_def, heg, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (by simp)]

private def colorMergeSubTag : colorMergeSub.HorizEdge → Bool
  | Sum.inl ⟨e, _⟩ => decide (e = s(0, 3) ∨ e = s(2, 1))
  | Sum.inr ⟨e, _⟩ => decide (e = s(2, 3))

private lemma colorMergeSubTag_eq_of_eqvGen {e₁ e₂ : colorMergeSub.HorizEdge}
    (h : Relation.EqvGen colorMergeSub.CellLinked e₁ e₂) :
    colorMergeSubTag e₁ = colorMergeSubTag e₂ := by
  induction h with
  | rel _ _ hr =>
    rw [ProductSubstructure.cellLinked_def] at hr
    rcases hr with ⟨a, a', b, b', C, hC, _, h1, h2, hne, rfl, rfl⟩ |
        ⟨a, a', b, b', C, hC, _, h1, h2, hne, rfl, rfl⟩ <;>
      (rw [cells_colorMergeSub_def] at hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
       dsimp only [colorMergeSubTag]
       rcases hC with rfl | rfl | rfl | rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Extended half-girth of the restricted middle link on `colorMergeSub` equals `2`. -/
theorem halfGirth_middleLink_restrict_colorMergeSub :
    halfGirth
      (colorMergeSupOrientation.restrict colorMergeSub_le_colorMergeSup).middleLink = 2 := by
  let P := colorMergeSub
  let O₁ := colorMergeSupOrientation.restrict colorMergeSub_le_colorMergeSup
  have h01A : P.undirHorizGraphA.Adj 0 1 := (undirHorizGraphA_colorMergeSub_iff 0 1).mpr (by simp)
  have h23A : P.undirHorizGraphA.Adj 2 3 := (undirHorizGraphA_colorMergeSub_iff 2 3).mpr (by simp)
  have h03A : P.undirHorizGraphA.Adj 0 3 := (undirHorizGraphA_colorMergeSub_iff 0 3).mpr (by simp)
  have h21A : P.undirHorizGraphA.Adj 2 1 := (undirHorizGraphA_colorMergeSub_iff 2 1).mpr (by simp)
  have h01B : P.undirHorizGraphB.Adj 0 1 := (undirHorizGraphB_colorMergeSub_iff 0 1).mpr (by simp)
  have h23B : P.undirHorizGraphB.Adj 2 3 := (undirHorizGraphB_colorMergeSub_iff 2 3).mpr (by simp)
  let c₁ := P.colorMap (Sum.inl ⟨s(0, 1), h01A⟩)
  let c₂ := P.colorMap (Sum.inl ⟨s(0, 3), h03A⟩)
  have hc1_ne_c2 : c₁ ≠ c₂ := by
    let liftTag : P.Color → Bool := Quotient.lift colorMergeSubTag
      fun _ _ h ↦ colorMergeSubTag_eq_of_eqvGen h
    intro heq
    have htag : colorMergeSubTag (Sum.inl ⟨s(0, 1), h01A⟩) =
        colorMergeSubTag (Sum.inl ⟨s(0, 3), h03A⟩) := congrArg liftTag heq
    dsimp only [colorMergeSubTag] at htag; exact absurd htag (by decide)
  have hc01 : P.colorMap (Sum.inl ⟨s(0, 1), h01A⟩) = P.colorMap (Sum.inr ⟨s(0, 1), h01B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(0, 0), (1, 1)})
      (by rw [cells_colorMergeSub_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc23 : P.colorMap (Sum.inl ⟨s(2, 3), h23A⟩) = P.colorMap (Sum.inr ⟨s(0, 1), h01B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(2, 0), (3, 1)})
      (by rw [cells_colorMergeSub_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc03 : P.colorMap (Sum.inl ⟨s(0, 3), h03A⟩) = P.colorMap (Sum.inr ⟨s(2, 3), h23B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(0, 2), (3, 3)})
      (by rw [cells_colorMergeSub_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc21 : P.colorMap (Sum.inl ⟨s(2, 1), h21A⟩) = P.colorMap (Sum.inr ⟨s(2, 3), h23B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(2, 2), (1, 3)})
      (by rw [cells_colorMergeSub_def]; simp) (by decide) (by simp) (by simp) (by decide)
  have hc23_eq_c1 : P.colorMap (Sum.inl ⟨s(2, 3), h23A⟩) = c₁ := hc23.trans hc01.symm
  have hc21_eq_c2 : P.colorMap (Sum.inl ⟨s(2, 1), h21A⟩) = c₂ := hc21.trans hc03.symm
  let u₀ : (Fin 6 ⊕ Fin 4) ⊕ P.MiddleVert := Sum.inl (Sum.inl 0)
  let u₁ : (Fin 6 ⊕ Fin 4) ⊕ P.MiddleVert := Sum.inr (c₁, .outDir)
  let u₂ : (Fin 6 ⊕ Fin 4) ⊕ P.MiddleVert := Sum.inl (Sum.inl 2)
  let u₃ : (Fin 6 ⊕ Fin 4) ⊕ P.MiddleVert := Sum.inr (c₂, .outDir)
  have hadj01 : O₁.middleLink.Adj u₀ u₁ := ⟨1, h01A, ⟨by simp, h01A⟩, rfl⟩
  have hadj12 : O₁.middleLink.Adj u₁ u₂ := ⟨3, h23A, ⟨by simp, h23A⟩, hc23_eq_c1⟩
  have hadj23 : O₁.middleLink.Adj u₂ u₃ := ⟨1, h21A, ⟨by simp, h21A⟩, hc21_eq_c2⟩
  have hadj30 : O₁.middleLink.Adj u₃ u₀ := ⟨3, h03A, ⟨by simp, h03A⟩, rfl⟩
  let w : O₁.middleLink.Walk u₀ u₀ :=
    .cons hadj01 (.cons hadj12 (.cons hadj23 (.cons hadj30 .nil)))
  have hw_cyc : w.IsCycle := by
    have h02 : u₀ ≠ u₂ := fun h ↦ by cases Sum.inl.inj (Sum.inl.inj h)
    have h13 : u₁ ≠ u₃ := fun h ↦ hc1_ne_c2 (Prod.mk.inj (Sum.inr.inj h)).1
    have h01 : u₀ ≠ u₁ := by nofun
    have h03 : u₀ ≠ u₃ := by nofun
    have h21 : u₂ ≠ u₁ := by nofun
    have h23 : u₂ ≠ u₃ := by nofun
    exact Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [w, Walk.isPath_def, h13, h23, h01.symm, h02.symm, h03.symm, h21.symm],
        by simp [w]⟩
  exact le_antisymm
    ((halfGirth_le_natCast_iff (n := 2)).mpr hw_cyc.egirth_le_length)
    ((natCast_le_halfGirth_iff (n := 2)).mpr O₁.four_le_egirth_middleLink)

/-- Sharpness of `HasNoFold` in simple-graph middle-link half-girth monotonicity: for
`colorMergeSub ≤ colorMergeSup` and `colorMergeSupOrientation`, half-girth strictly increases from
`2` to `⊤`. -/
theorem not_halfGirth_middleLink_le_of_colorMerge :
    colorMergeSub ≤ colorMergeSup ∧ colorMergeSub.IsEven ∧ colorMergeSup.IsEven ∧
      ¬ (halfGirth colorMergeSupOrientation.middleLink ≤
        halfGirth
          (colorMergeSupOrientation.restrict colorMergeSub_le_colorMergeSup).middleLink) := by
  refine ⟨colorMergeSub_le_colorMergeSup, isEven_colorMergeSub, isEven_colorMergeSup, ?_⟩
  rw [halfGirth_middleLink_colorMergeSup, halfGirth_middleLink_restrict_colorMergeSub]; simp

end ColorMergeCounterexample

end Papers.arxiv_2501_07646
