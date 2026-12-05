module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.WeaklyBipartitive
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

/-!
# Bi-Joins, Weakly-Bipartitive Systems, and Bi-Join Decompositions

This module develops the combinatorial theory of bi-joins of finite undirected graphs
(`SimpleGraph V`), proves their pure first-order characterization and unconditional crossing
closure, constructs the weakly-bipartitive system `bijoinSystem` and strong-bi-join laminar
system `bijoinLaminar`, defines the bi-join decomposition structure `(T, F)` equipped with four
auxiliary marker vertices (`X'`, `X \ X'`, `Y'`, `Y \ Y'`) per non-root node (`main.tex:234, 571`),
and proves exact graph reconstruction (`adj_iff_of_bijoinDecomp`).

## Main definitions

- `IsBijoin`, `bijoinSystem`, `IsStrongBijoin`, `bijoinLaminar`: bi-joins, their weakly-bipartitive
  system, and the rooted strong-bi-join laminar set system.
- `BijoinDecompRelSym`, `bijoinDecompVocab`: relational vocabulary
  `{desc, isTreeNode, isX0, isX1, isY0, isY1, markerOf, isNonemptyMarker, bagAdj}`.
- `bijoinX0`, `bijoinX1`, `bijoinY0`, `bijoinY1`, `bijoinMarkerSet`, `BijoinInSameBag`,
  `bijoinBagAdj`, `BijoinNode`, `bijoinDecompStruct`: bi-join decomposition `(T, F)` oriented by
  a leaf-leader assignment `lead`.
- `BijoinStepUp`, `BijoinReaches`: structural upward routing relations on `(T, F)`.

## Main results

- `isBijoin_iff_forall_two`: pure first-order characterization of bi-joins.
- `isBijoin_inter_of_crosses`: unconditional crossing-closure of bi-joins.
- `bijoinLaminar_eq_strongLaminar`: agreement with `(bijoinSystem G hcard).rootedWeaklyPartitive r`.
- `bijoinBagAdj_iff_of_mem`: uniformity of adjacency between same-bag auxiliary markers.
- `adj_iff_of_bijoinDecomp`: exact reconstruction of `G.Adj u v` from `(T, F)`.
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Bi-Joins of Undirected Graphs and Weakly-Bipartitive Structure -/

/-- A subset `X : Set V` is a *bi-join* of an undirected graph `G : SimpleGraph V`
(`main.tex:571`) if `X` is nonempty and proper (`X ≠ Set.univ`), and there exist `X', Y' : Set V`
such that between `X` and `Xᶜ`, `X ∩ X'` is complete to `Xᶜ ∩ Y'`, `X \ X'` is complete to
`Xᶜ \ Y'`, and there are no other edges across `{X, Xᶜ}`. -/
def IsBijoin {V : Type u} (G : SimpleGraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ X ≠ Set.univ ∧
  ∃ X' Y' : Set V, ∀ ⦃u v : V⦄, u ∈ X → v ∉ X →
    (G.Adj u v ↔ (u ∈ X' ∧ v ∈ Y') ∨ (u ∉ X' ∧ v ∉ Y'))

/-- Pure first-order characterization of bi-joins: every two vertices in `X` have either identical
or complementary neighbourhoods in `Xᶜ`. -/
theorem isBijoin_iff_forall_two {V : Type u} (G : SimpleGraph V) (X : Set V) :
    IsBijoin G X ↔
      X.Nonempty ∧ X ≠ Set.univ ∧
      ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ X → u₂ ∈ X →
        (∀ v ∉ X, G.Adj u₁ v ↔ G.Adj u₂ v) ∨ (∀ v ∉ X, G.Adj u₁ v ↔ ¬ G.Adj u₂ v) := by
  constructor
  · rintro ⟨hne, hneU, X', Y', hXY⟩
    refine ⟨hne, hneU, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    by_cases h1 : u₁ ∈ X' <;> by_cases h2 : u₂ ∈ X'
    · left; intro v hv
      rw [hXY hu₁ hv, hXY hu₂ hv]; simp [h1, h2]
    · right; intro v hv
      rw [hXY hu₁ hv, hXY hu₂ hv]; simp [h1, h2]
    · right; intro v hv
      rw [hXY hu₁ hv, hXY hu₂ hv]; simp [h1, h2]
    · left; intro v hv
      rw [hXY hu₁ hv, hXY hu₂ hv]; simp [h1, h2]
  · rintro ⟨hne, hneU, htwo⟩
    rcases hne with ⟨u₀, hu₀⟩
    refine ⟨⟨u₀, hu₀⟩, hneU,
      {u : V | u ∈ X ∧ ∀ v ∉ X, G.Adj u v ↔ G.Adj u₀ v},
      {v : V | v ∉ X ∧ G.Adj u₀ v}, fun u v hu hv ↦ ?_⟩
    by_cases hsame : ∀ w ∉ X, G.Adj u w ↔ G.Adj u₀ w
    · have huX' : u ∈ {u : V | u ∈ X ∧ ∀ w ∉ X, G.Adj u w ↔ G.Adj u₀ w} := ⟨hu, hsame⟩
      simp only [huX', true_and, not_true_eq_false, false_and, or_false, Set.mem_ofPred_eq, hv,
        not_false_eq_true]
      exact hsame v hv
    · have hopp : ∀ w ∉ X, G.Adj u w ↔ ¬ G.Adj u₀ w :=
        (htwo hu hu₀).resolve_left hsame
      have huX' : u ∉ {u : V | u ∈ X ∧ ∀ w ∉ X, G.Adj u w ↔ G.Adj u₀ w} := fun h ↦ hsame h.2
      simp only [huX', false_and, not_false_eq_true, true_and, false_or, Set.mem_ofPred_eq, hv]
      exact hopp v hv

/-- Bi-joins are symmetric under complementation. -/
theorem isBijoin_compl {V : Type u} (G : SimpleGraph V) (X : Set V) :
    IsBijoin G Xᶜ ↔ IsBijoin G X := by
  have hAux : ∀ {S : Set V}, IsBijoin G S → IsBijoin G Sᶜ := fun {S} ⟨hne, hneU, X', Y', hXY⟩ ↦ by
    refine ⟨?_, ?_, Y', X', fun u v hu hv ↦ ?_⟩
    · by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h; exact hneU h
    · intro h; rcases hne with ⟨x, hx⟩
      have : x ∈ Sᶜ := h ▸ Set.mem_univ x; exact this hx
    · rw [G.adj_comm, hXY (not_not.1 hv) hu]; tauto
  exact ⟨fun h ↦ compl_compl X ▸ hAux h, hAux⟩

/-- Every singleton is a bi-join in any graph on at least two vertices. -/
theorem isBijoin_singleton {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) (u : V) : IsBijoin G ({u} : Set V) := by
  rw [isBijoin_iff_forall_two]
  refine ⟨Set.singleton_nonempty u, ?_, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  · intro hU
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨v, hvu⟩ := exists_ne u
    exact hvu (Set.mem_singleton_iff.1 (hU ▸ Set.mem_univ v))
  · left; intro v _
    rw [Set.mem_singleton_iff.1 hu₁, Set.mem_singleton_iff.1 hu₂]

/-- Crossing bi-joins of any undirected graph are closed under intersection. -/
theorem isBijoin_inter_of_crosses {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hA : IsBijoin G (A : Set V)) (hB : IsBijoin G (B : Set V))
    (hcr : Finset.Crosses A B) : IsBijoin G ((A ∩ B : Finset V) : Set V) := by
  rcases Finset.crosses_def.1 hcr with ⟨⟨q11, hq11A, hq11B⟩, _, _, ⟨q00, hq00A, hq00B⟩⟩
  have hAtwo := (isBijoin_iff_forall_two G (A : Set V)).1 hA
  have hBtwo := (isBijoin_iff_forall_two G (B : Set V)).1 hB
  rw [isBijoin_iff_forall_two]
  refine ⟨⟨q11, Finset.mem_inter.2 ⟨hq11A, hq11B⟩⟩, ?_, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  · intro hU
    have : q00 ∈ ((A ∩ B : Finset V) : Set V) := hU ▸ Set.mem_univ q00
    exact hq00A (Finset.mem_inter.1 (Finset.mem_coe.1 this)).1
  · rcases Finset.mem_inter.1 (Finset.mem_coe.1 hu₁) with ⟨hu₁A, hu₁B⟩
    rcases Finset.mem_inter.1 (Finset.mem_coe.1 hu₂) with ⟨hu₂A, hu₂B⟩
    have hqA : q00 ∉ (A : Set V) := fun h ↦ hq00A (Finset.mem_coe.1 h)
    have hqB : q00 ∉ (B : Set V) := fun h ↦ hq00B (Finset.mem_coe.1 h)
    rcases hAtwo.2.2 hu₁A hu₂A with hAsame | hAopp <;>
    rcases hBtwo.2.2 hu₁B hu₂B with hBsame | hBopp
    · left; intro v hv
      by_cases hvA : v ∈ A
      · exact hBsame v (fun hvB ↦ hv (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hvA, hvB⟩)))
      · exact hAsame v hvA
    · exfalso; exact iff_not_self ((hAsame q00 hqA).symm.trans (hBopp q00 hqB))
    · exfalso; exact iff_not_self ((hBsame q00 hqB).symm.trans (hAopp q00 hqA))
    · right; intro v hv
      by_cases hvA : v ∈ A
      · exact hBopp v (fun hvB ↦ hv (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hvA, hvB⟩)))
      · exact hAopp v hvA

/-- The weakly-bipartitive system of all bi-joins of any finite undirected graph on `≥ 2`
vertices. -/
noncomputable def bijoinSystem {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) : WeaklyBipartitiveSystem V where
  sides := by
    classical
    exact Finset.univ.filter fun F : Finset V ↦ IsBijoin G (F : Set V)
  nontrivial_card := hcard
  nonempty_of_mem {F} hF := by
    classical
    exact Finset.coe_nonempty.1 (Finset.mem_filter.1 hF).2.1
  ne_univ_of_mem {F} hF hU := by
    classical
    exact (Finset.mem_filter.1 hF).2.2.1 (by rw [hU, Finset.coe_univ])
  compl_mem {F} hF := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.coe_compl]
    exact (isBijoin_compl G (F : Set V)).2 (Finset.mem_filter.1 hF).2
  singleton_mem u := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.coe_singleton]
    exact isBijoin_singleton G hcard u
  inter_mem {A B} hA hB hcr := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      isBijoin_inter_of_crosses (Finset.mem_filter.1 hA).2 (Finset.mem_filter.1 hB).2 hcr⟩

theorem mem_bijoinSystem_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) (F : Finset V) :
    F ∈ (bijoinSystem G hcard).sides ↔ IsBijoin G (F : Set V) := by
  classical
  simp [bijoinSystem]

/-- A subset `F : Finset V` is a *strong bi-join* of `G` if `F` is a bi-join of `G` and crosses
no other bi-join of `G`. -/
def IsStrongBijoin {V : Type u} (G : SimpleGraph V) (F : Finset V) : Prop :=
  IsBijoin G (F : Set V) ∧ ∀ H : Finset V, IsBijoin G (H : Set V) → ¬ Finset.Crosses F H

theorem isStrongBijoin_iff {V : Type u} (G : SimpleGraph V) (F : Finset V) :
    IsStrongBijoin G F ↔
      IsBijoin G (F : Set V) ∧ ∀ H : Finset V, IsBijoin G (H : Set V) → ¬ Finset.Crosses F H :=
  Iff.rfl

/-- For any finite nonempty undirected graph `G` and root `r : V`, the strong bi-joins avoiding
`r` together with `Finset.univ` and `{r}` form a laminar set system `bijoinLaminar G r`. -/
noncomputable def bijoinLaminar {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (r : V) : LaminarSystem V where
  family := by
    classical
    exact Finset.univ.filter fun F : Finset V ↦
      F = Finset.univ ∨ F = {r} ∨ (r ∉ F ∧ IsStrongBijoin G F)
  univ_mem := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
  nonempty_of_mem F hF := by
    classical
    rcases (Finset.mem_filter.1 hF).2 with rfl | rfl | ⟨_, hS⟩
    · exact Finset.univ_nonempty
    · exact Finset.singleton_nonempty r
    · exact Finset.coe_nonempty.1 hS.1.1
  singleton_mem u := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hur : u = r
    · subst hur; exact Or.inr (Or.inl rfl)
    · have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, r, hur⟩
      refine Or.inr (Or.inr ⟨by simp [Ne.symm hur], ?_, fun H _ hcr ↦ ?_⟩)
      · rw [Finset.coe_singleton]; exact isBijoin_singleton G hcard u
      · rcases Finset.crosses_def.1 hcr with ⟨⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩, _, _⟩
        rw [Finset.mem_singleton.1 hx1] at hx2
        rw [Finset.mem_singleton.1 hy1] at hy2
        exact hy2 hx2
  laminar F₁ hF₁ F₂ hF₂ := by
    classical
    rcases (Finset.mem_filter.1 hF₁).2 with rfl | rfl | ⟨hr₁, hS₁⟩
    · exact Finset.NestedOrDisjoint.of_superset (Finset.subset_univ F₂)
    · by_cases hr : r ∈ F₂
      · exact Finset.NestedOrDisjoint.of_subset (Finset.singleton_subset_iff.2 hr)
      · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_singleton_left.2 hr)
    · rcases (Finset.mem_filter.1 hF₂).2 with rfl | rfl | ⟨hr₂, hS₂⟩
      · exact Finset.NestedOrDisjoint.of_subset (Finset.subset_univ F₁)
      · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_singleton_right.2 hr₁)
      · exact (Finset.not_crosses_iff_nestedOrDisjoint hr₁ hr₂).1 (hS₁.2 F₂ hS₂.1)

theorem mem_bijoinLaminar_iff {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (r : V) (F : Finset V) :
    F ∈ (bijoinLaminar G r).family ↔
      F = Finset.univ ∨ F = {r} ∨ (r ∉ F ∧ IsStrongBijoin G F) := by
  classical
  simp [bijoinLaminar]

/-- Every non-root node of `bijoinLaminar G r` is a bi-join of `G`. -/
theorem isBijoin_of_ne_root {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (r : V) {N : (bijoinLaminar G r).Node}
    (hne : N ≠ (bijoinLaminar G r).laminarTree.root) : IsBijoin G (N.1 : Set V) := by
  have hneU : N.1 ≠ Finset.univ := fun h ↦ hne (Subtype.ext h)
  rcases (mem_bijoinLaminar_iff G r N.1).1 N.2 with hU | hR | ⟨_, hS⟩
  · exact (hneU hU).elim
  · have hcard : 2 ≤ Fintype.card V := by
      have hlt : ({r} : Finset V).card < (Finset.univ : Finset V).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hR ▸ hneU))
      have hlt' : 1 < Fintype.card V := by simpa using hlt
      omega
    rw [hR, Finset.coe_singleton]; exact isBijoin_singleton G hcard r
  · exact hS.1

/-- On any graph with `2 ≤ |V|`, `bijoinLaminar G r` agrees identically with the strong laminar
tree of `(bijoinSystem G hcard).rootedWeaklyPartitive r`. -/
theorem bijoinLaminar_eq_strongLaminar {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) (r : V) :
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    (bijoinLaminar G r).family =
      ((bijoinSystem G hcard).rootedWeaklyPartitive r).strongLaminar.family := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let B := bijoinSystem G hcard
  let S := B.rootedWeaklyPartitive r
  ext F
  rw [mem_bijoinLaminar_iff G r F, S.mem_strongLaminar_iff, S.isStrong_iff,
    B.mem_rootedWeaklyPartitive_iff r F]
  constructor
  · rintro (rfl | rfl | ⟨hrF, hFbj, hFnc⟩)
    · exact ⟨Or.inl rfl, fun H _ ↦ not_overlaps_univ_left H⟩
    · exact ⟨Or.inr (Or.inl rfl), fun H _ ↦ not_overlaps_singleton_left r H⟩
    · refine ⟨Or.inr (Or.inr ⟨(mem_bijoinSystem_iff G hcard F).2 hFbj, hrF⟩), fun H hH hov ↦ ?_⟩
      rcases (B.mem_rootedWeaklyPartitive_iff r H).1 hH with rfl | rfl | ⟨hHside, hrH⟩
      · exact not_overlaps_univ_left F hov.symm
      · exact not_overlaps_singleton_left r F hov.symm
      · refine hFnc H ((mem_bijoinSystem_iff G hcard H).1 hHside) ?_
        rw [Finset.crosses_def]
        rcases overlaps_iff.1 hov with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
        exact ⟨⟨a, (Finset.mem_inter.1 ha).1, (Finset.mem_inter.1 ha).2⟩,
          ⟨b, (Finset.mem_sdiff.1 hb).1, (Finset.mem_sdiff.1 hb).2⟩,
          ⟨c, (Finset.mem_sdiff.1 hc).1, (Finset.mem_sdiff.1 hc).2⟩, ⟨r, hrF, hrH⟩⟩
  · rintro ⟨rfl | rfl | ⟨hFside, hrF⟩, hnov⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨hrF, (mem_bijoinSystem_iff G hcard F).1 hFside,
        fun H hHbj hcr ↦ ?_⟩)
      have hHside : H ∈ B.sides := (mem_bijoinSystem_iff G hcard H).2 hHbj
      let H' := Finset.sideAvoiding r H
      have hH'mem : H' ∈ S.family := (B.mem_sides_iff_sideAvoiding r H).1 hHside
      have hcr' : Finset.Crosses F H' := by
        by_cases hrH : r ∈ H
        · simp only [H', Finset.sideAvoiding_of_mem hrH]
          exact Finset.crosses_compl_right.2 hcr
        · simp only [H', Finset.sideAvoiding_of_notMem hrH]; exact hcr
      rcases Finset.crosses_def.1 hcr' with ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩, ⟨c, hc1, hc2⟩, _⟩
      exact hnov H' hH'mem (overlaps_iff.2 ⟨⟨a, Finset.mem_inter.2 ⟨ha1, ha2⟩⟩,
        ⟨b, Finset.mem_sdiff.2 ⟨hb1, hb2⟩⟩, ⟨c, Finset.mem_sdiff.2 ⟨hc1, hc2⟩⟩⟩)

/-! ### Bi-Join Decomposition Structure `(T, F)` and Exact Graph Reconstruction -/

/-- Relation symbols for a bi-join decomposition `(T, F)` with four auxiliary marker vertices
(`X'`, `X \ X'`, `Y'`, `Y \ Y'`) per non-root node of the strong-bi-join tree `T`
(`main.tex:234, 571`). -/
inductive BijoinDecompRelSym : ℕ → Type
  /-- Tree descendant relation `desc(x, y)` on tree nodes of `T`. -/
  | desc : BijoinDecompRelSym 2
  /-- Unary predicate identifying tree nodes of `T`. -/
  | isTreeNode : BijoinDecompRelSym 1
  /-- Unary predicate identifying the `X'` auxiliary marker of a non-root node. -/
  | isX0 : BijoinDecompRelSym 1
  /-- Unary predicate identifying the `X \ X'` auxiliary marker of a non-root node. -/
  | isX1 : BijoinDecompRelSym 1
  /-- Unary predicate identifying the `Y'` auxiliary marker of a non-root node. -/
  | isY0 : BijoinDecompRelSym 1
  /-- Unary predicate identifying the `Y \ Y'` auxiliary marker of a non-root node. -/
  | isY1 : BijoinDecompRelSym 1
  /-- Binary relation `markerOf(m, t)` associating each auxiliary marker `m` to its tree node. -/
  | markerOf : BijoinDecompRelSym 2
  /-- Unary predicate identifying auxiliary markers whose represented vertex subset is nonempty. -/
  | isNonemptyMarker : BijoinDecompRelSym 1
  /-- Symmetric bag-graph adjacency `bagAdj(x, y)` between auxiliary markers in the same bag. -/
  | bagAdj : BijoinDecompRelSym 2

/-- Extended relational vocabulary for bi-join decompositions `(T, F)`. -/
@[expose] def bijoinDecompVocab : ExtVocab where
  Rel := BijoinDecompRelSym
  SetPred := fun _ ↦ PEmpty

section BijoinDecompStruct

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (r : V)

/-- Canonical `X'`-part of a bi-join node `N` oriented by leaf-leader `lead N ∈ N.1`. -/
def bijoinX0 (lead : (bijoinLaminar G r).Node → V) (N : (bijoinLaminar G r).Node) : Set V :=
  {u : V | u ∈ N.1 ∧ ∀ v ∉ N.1, G.Adj u v ↔ G.Adj (lead N) v}

/-- Canonical `X \ X'`-part of a bi-join node `N` oriented by leaf-leader `lead N ∈ N.1`. -/
def bijoinX1 (lead : (bijoinLaminar G r).Node → V) (N : (bijoinLaminar G r).Node) : Set V :=
  {u : V | u ∈ N.1 ∧ ¬ ∀ v ∉ N.1, G.Adj u v ↔ G.Adj (lead N) v}

/-- Canonical `Y'`-part of a bi-join node `N` oriented by leaf-leader `lead N ∈ N.1`. -/
def bijoinY0 (lead : (bijoinLaminar G r).Node → V) (N : (bijoinLaminar G r).Node) : Set V :=
  {v : V | v ∉ N.1 ∧ G.Adj (lead N) v}

/-- Canonical `Y \ Y'`-part of a bi-join node `N` oriented by leaf-leader `lead N ∈ N.1`. -/
def bijoinY1 (lead : (bijoinLaminar G r).Node → V) (N : (bijoinLaminar G r).Node) : Set V :=
  {v : V | v ∉ N.1 ∧ ¬ G.Adj (lead N) v}

theorem mem_bijoinX0_iff (lead : (bijoinLaminar G r).Node → V)
    (N : (bijoinLaminar G r).Node) (u : V) :
    u ∈ bijoinX0 G r lead N ↔ u ∈ N.1 ∧ ∀ v ∉ N.1, G.Adj u v ↔ G.Adj (lead N) v := Iff.rfl

theorem mem_bijoinX1_iff (lead : (bijoinLaminar G r).Node → V)
    (N : (bijoinLaminar G r).Node) (u : V) :
    u ∈ bijoinX1 G r lead N ↔ u ∈ N.1 ∧ ¬ ∀ v ∉ N.1, G.Adj u v ↔ G.Adj (lead N) v := Iff.rfl

theorem mem_bijoinY0_iff (lead : (bijoinLaminar G r).Node → V)
    (N : (bijoinLaminar G r).Node) (v : V) :
    v ∈ bijoinY0 G r lead N ↔ v ∉ N.1 ∧ G.Adj (lead N) v := Iff.rfl

theorem mem_bijoinY1_iff (lead : (bijoinLaminar G r).Node → V)
    (N : (bijoinLaminar G r).Node) (v : V) :
    v ∈ bijoinY1 G r lead N ↔ v ∉ N.1 ∧ ¬ G.Adj (lead N) v := Iff.rfl

/-- Vertex subset represented by copy index `k : Fin 5` of node `N` (`0` = tree node;
`1, 2, 3, 4` = `X', X \ X', Y', Y \ Y'`). -/
def bijoinMarkerSet (lead : (bijoinLaminar G r).Node → V) (N : (bijoinLaminar G r).Node) :
    Fin 5 → Set V
  | 0 => ∅
  | 1 => bijoinX0 G r lead N
  | 2 => bijoinX1 G r lead N
  | 3 => bijoinY0 G r lead N
  | 4 => bijoinY1 G r lead N

@[simp] theorem bijoinMarkerSet_one (lead : (bijoinLaminar G r).Node → V)
    (N : (bijoinLaminar G r).Node) : bijoinMarkerSet G r lead N 1 = bijoinX0 G r lead N := by
  rfl

@[simp] theorem bijoinMarkerSet_two (lead : (bijoinLaminar G r).Node → V)
    (N : (bijoinLaminar G r).Node) : bijoinMarkerSet G r lead N 2 = bijoinX1 G r lead N := by
  rfl

@[simp] theorem bijoinMarkerSet_three (lead : (bijoinLaminar G r).Node → V)
    (N : (bijoinLaminar G r).Node) : bijoinMarkerSet G r lead N 3 = bijoinY0 G r lead N := by
  rfl

@[simp] theorem bijoinMarkerSet_four (lead : (bijoinLaminar G r).Node → V)
    (N : (bijoinLaminar G r).Node) : bijoinMarkerSet G r lead N 4 = bijoinY1 G r lead N := by
  rfl

/-- Two node-copy pairs `(N₁, k₁)` and `(N₂, k₂)` belong to the same bag of the bi-join
decomposition `T` when either they are `X`-markers of distinct siblings, or one is an `X`-marker
of a child and the other is a `Y`-marker of its non-root parent. -/
def BijoinInSameBag (x y : (bijoinLaminar G r).Node × Fin 5) : Prop :=
  let T := (bijoinLaminar G r).laminarTree
  (x.1 ≠ y.1 ∧ (∃ p, T.IsChild x.1 p ∧ T.IsChild y.1 p) ∧
      (x.2 = 1 ∨ x.2 = 2) ∧ (y.2 = 1 ∨ y.2 = 2)) ∨
  (T.IsChild x.1 y.1 ∧ y.1 ≠ T.root ∧ (x.2 = 1 ∨ x.2 = 2) ∧ (y.2 = 3 ∨ y.2 = 4)) ∨
  (T.IsChild y.1 x.1 ∧ x.1 ≠ T.root ∧ (x.2 = 3 ∨ x.2 = 4) ∧ (y.2 = 1 ∨ y.2 = 2))

theorem bijoinInSameBag_iff (x y : (bijoinLaminar G r).Node × Fin 5) :
    BijoinInSameBag G r x y ↔
      let T := (bijoinLaminar G r).laminarTree
      (x.1 ≠ y.1 ∧ (∃ p, T.IsChild x.1 p ∧ T.IsChild y.1 p) ∧
          (x.2 = 1 ∨ x.2 = 2) ∧ (y.2 = 1 ∨ y.2 = 2)) ∨
      (T.IsChild x.1 y.1 ∧ y.1 ≠ T.root ∧ (x.2 = 1 ∨ x.2 = 2) ∧ (y.2 = 3 ∨ y.2 = 4)) ∨
      (T.IsChild y.1 x.1 ∧ x.1 ≠ T.root ∧ (x.2 = 3 ∨ x.2 = 4) ∧ (y.2 = 1 ∨ y.2 = 2)) :=
  Iff.rfl

/-- Symmetric bag-graph adjacency `F` between auxiliary marker vertices in the same bag. -/
def bijoinBagAdj (lead : (bijoinLaminar G r).Node → V)
    (x y : (bijoinLaminar G r).Node × Fin 5) : Prop :=
  BijoinInSameBag G r x y ∧
  ∃ u ∈ bijoinMarkerSet G r lead x.1 x.2, ∃ v ∈ bijoinMarkerSet G r lead y.1 y.2, G.Adj u v

theorem bijoinBagAdj_iff (lead : (bijoinLaminar G r).Node → V)
    (x y : (bijoinLaminar G r).Node × Fin 5) :
    bijoinBagAdj G r lead x y ↔
      BijoinInSameBag G r x y ∧
      ∃ u ∈ bijoinMarkerSet G r lead x.1 x.2, ∃ v ∈ bijoinMarkerSet G r lead y.1 y.2, G.Adj u v :=
  Iff.rfl

/-- Universe of the bi-join decomposition `(T, F)`: tree nodes `(N, 0)` together with four
auxiliary marker vertices `(N, 1..4)` for every non-root node `N ≠ root`. -/
@[expose] def BijoinNode : Type u :=
  {p : (bijoinLaminar G r).Node × Fin 5 // p.2 = 0 ∨ p.1 ≠ (bijoinLaminar G r).laminarTree.root}

/-- The bi-join decomposition structure `(T, F)` of `G` rooted at `r` and oriented by leaf-leader
function `lead` (`main.tex:234, 571`). -/
@[expose] noncomputable def bijoinDecompStruct (lead : (bijoinLaminar G r).Node → V) :
    ExtStructure.{u} bijoinDecompVocab where
  Univ := BijoinNode G r
  fintypeUniv := by
    classical
    exact Subtype.fintype _
  relMap
    | .desc, xs => (xs 0).1.2 = 0 ∧ (xs 1).1.2 = 0 ∧
        (bijoinLaminar G r).laminarTree.desc (xs 0).1.1 (xs 1).1.1
    | .isTreeNode, xs => (xs 0).1.2 = 0
    | .isX0, xs => (xs 0).1.2 = 1
    | .isX1, xs => (xs 0).1.2 = 2
    | .isY0, xs => (xs 0).1.2 = 3
    | .isY1, xs => (xs 0).1.2 = 4
    | .markerOf, xs => (xs 0).1.2 ≠ 0 ∧ (xs 1).1.2 = 0 ∧ (xs 0).1.1 = (xs 1).1.1
    | .isNonemptyMarker, xs => (xs 0).1.2 ≠ 0 ∧
        (bijoinMarkerSet G r lead (xs 0).1.1 (xs 0).1.2).Nonempty
    | .bagAdj, xs => bijoinBagAdj G r lead (xs 0).1 (xs 1).1
  setPredMap P := nomatch P

/-- For a non-root node `N` with `lead N ∈ N.1`, every vertex in `bijoinX1` has the exact
complementary outside neighbourhood to `lead N`. -/
private theorem bijoinX1_adj_iff {lead : (bijoinLaminar G r).Node → V}
    (hlead : ∀ N, lead N ∈ N.1) {N : (bijoinLaminar G r).Node}
    (hne : N ≠ (bijoinLaminar G r).laminarTree.root) {u : V}
    (hu : u ∈ bijoinX1 G r lead N) {v : V} (hv : v ∉ N.1) :
    G.Adj u v ↔ ¬ G.Adj (lead N) v := by
  have htwo := (isBijoin_iff_forall_two G (N.1 : Set V)).1 (isBijoin_of_ne_root G r hne)
  exact (htwo.2.2 hu.1 (hlead N)).resolve_left hu.2 v hv

/-- Two vertices in the same `X`-marker (`1` or `2`) of a non-root node have identical outside
neighbourhoods. -/
private theorem bijoinMarkerSet_X_uniform {lead : (bijoinLaminar G r).Node → V}
    (hlead : ∀ N, lead N ∈ N.1) {N : (bijoinLaminar G r).Node}
    (hne : N ≠ (bijoinLaminar G r).laminarTree.root) {k : Fin 5} (hk : k = 1 ∨ k = 2)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ bijoinMarkerSet G r lead N k)
    (hu₂ : u₂ ∈ bijoinMarkerSet G r lead N k) {v : V} (hv : v ∉ N.1) :
    G.Adj u₁ v ↔ G.Adj u₂ v := by
  rcases hk with rfl | rfl
  · exact (hu₁.2 v hv).trans (hu₂.2 v hv).symm
  · exact (bijoinX1_adj_iff G r hlead hne hu₁ hv).trans
      (bijoinX1_adj_iff G r hlead hne hu₂ hv).symm

/-- Two vertices in the same `Y`-marker (`3` or `4`) of a non-root node have identical inside
neighbourhoods. -/
private theorem bijoinMarkerSet_Y_uniform {lead : (bijoinLaminar G r).Node → V}
    (hlead : ∀ N, lead N ∈ N.1) {N : (bijoinLaminar G r).Node}
    (hne : N ≠ (bijoinLaminar G r).laminarTree.root) {k : Fin 5} (hk : k = 3 ∨ k = 4)
    {u : V} (hu : u ∈ N.1) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ bijoinMarkerSet G r lead N k) (hv₂ : v₂ ∈ bijoinMarkerSet G r lead N k) :
    G.Adj u v₁ ↔ G.Adj u v₂ := by
  have hsame : G.Adj (lead N) v₁ ↔ G.Adj (lead N) v₂ := by
    rcases hk with rfl | rfl
    · exact iff_of_true hv₁.2 hv₂.2
    · exact iff_of_false hv₁.2 hv₂.2
  have hv₁not : v₁ ∉ N.1 := by rcases hk with rfl | rfl <;> exact hv₁.1
  have hv₂not : v₂ ∉ N.1 := by rcases hk with rfl | rfl <;> exact hv₂.1
  by_cases h0 : ∀ v ∉ N.1, G.Adj u v ↔ G.Adj (lead N) v
  · exact (h0 v₁ hv₁not).trans (hsame.trans (h0 v₂ hv₂not).symm)
  · have hu1 : u ∈ bijoinX1 G r lead N := ⟨hu, h0⟩
    exact (bijoinX1_adj_iff G r hlead hne hu1 hv₁not).trans
      ((not_congr hsame).trans (bijoinX1_adj_iff G r hlead hne hu1 hv₂not).symm)

/-- **Uniformity theorem**: in any pair of markers in the same bag of the bi-join decomposition,
`G`-adjacency between their represented vertex sets is either complete or empty. -/
theorem bijoinBagAdj_iff_of_mem {lead : (bijoinLaminar G r).Node → V}
    (hlead : ∀ N, lead N ∈ N.1) {x y : (bijoinLaminar G r).Node × Fin 5}
    (hbag : BijoinInSameBag G r x y)
    {u v : V} (hu : u ∈ bijoinMarkerSet G r lead x.1 x.2)
    (hv : v ∈ bijoinMarkerSet G r lead y.1 y.2) :
    bijoinBagAdj G r lead x y ↔ G.Adj u v := by
  let L := bijoinLaminar G r
  let T := L.laminarTree
  constructor
  · rintro ⟨_, u', hu', v', hv', huv'⟩
    rcases hbag with ⟨hne, ⟨p, hx, hy⟩, hxk, hyk⟩ | ⟨hxy, hyr, hxk, hyk⟩ | ⟨hyx, hxr, hxk, hyk⟩
    · have hdisj : Disjoint x.1.1 y.1.1 := L.disjoint_of_isChild_ne hx hy hne
      have hxr : x.1 ≠ T.root := fun h ↦ hx.ne (T.desc_antisymm hx.desc (h ▸ T.desc_root p))
      have hyr : y.1 ≠ T.root := fun h ↦ hy.ne (T.desc_antisymm hy.desc (h ▸ T.desc_root p))
      have hv'_in : v' ∈ y.1.1 := by rcases hyk with h | h <;> rw [h] at hv' <;> exact hv'.1
      have hu_in : u ∈ x.1.1 := by rcases hxk with h | h <;> rw [h] at hu <;> exact hu.1
      have h1 : G.Adj u' v' ↔ G.Adj u v' :=
        bijoinMarkerSet_X_uniform G r hlead hxr hxk hu' hu (Finset.disjoint_right.1 hdisj hv'_in)
      have h2 : G.Adj v' u ↔ G.Adj v u :=
        bijoinMarkerSet_X_uniform G r hlead hyr hyk hv' hv (Finset.disjoint_left.1 hdisj hu_in)
      exact (h2.1 (h1.1 huv').symm).symm
    · have hxr : x.1 ≠ T.root := fun h ↦ hxy.ne (T.desc_antisymm hxy.desc (h ▸ T.desc_root y.1))
      have hv'_out : v' ∉ y.1.1 := by rcases hyk with h | h <;> rw [h] at hv' <;> exact hv'.1
      have hu_in : u ∈ x.1.1 := by rcases hxk with h | h <;> rw [h] at hu <;> exact hu.1
      have h1 : G.Adj u' v' ↔ G.Adj u v' :=
        bijoinMarkerSet_X_uniform G r hlead hxr hxk hu' hu (fun h ↦ hv'_out (hxy.desc h))
      have h2 : G.Adj u v' ↔ G.Adj u v :=
        bijoinMarkerSet_Y_uniform G r hlead hyr hyk (hxy.desc hu_in) hv' hv
      exact h2.1 (h1.1 huv')
    · have hyr : y.1 ≠ T.root := fun h ↦ hyx.ne (T.desc_antisymm hyx.desc (h ▸ T.desc_root x.1))
      have hu_out : u ∉ x.1.1 := by rcases hxk with h | h <;> rw [h] at hu <;> exact hu.1
      have hv'_in : v' ∈ y.1.1 := by rcases hyk with h | h <;> rw [h] at hv' <;> exact hv'.1
      have h1 : G.Adj v' u' ↔ G.Adj v' u :=
        bijoinMarkerSet_Y_uniform G r hlead hxr hxk (hyx.desc hv'_in) hu' hu
      have h2 : G.Adj v' u ↔ G.Adj v u :=
        bijoinMarkerSet_X_uniform G r hlead hyr hyk hv' hv (fun h ↦ hu_out (hyx.desc h))
      exact (h2.1 (h1.1 huv'.symm)).symm
  · intro huv
    exact ⟨hbag, u, hu, v, hv, huv⟩

/-- One upward routing step in the bi-join decomposition `(T, F)`: from an `X`-marker `x` of a
child `c` of a non-root node `p`, to the unique `X`-marker `y` of `p` (`1` for `X0`, `2` for `X1`)
determined purely from `(T, F)` via `isNonemptyMarker` and `bagAdj`. -/
def BijoinStepUp (lead : (bijoinLaminar G r).Node → V) (x y : BijoinNode G r) : Prop :=
  let T := (bijoinLaminar G r).laminarTree
  T.IsChild x.1.1 y.1.1 ∧ y.1.1 ≠ T.root ∧
  (x.1.2 = 1 ∨ x.1.2 = 2) ∧ (y.1.2 = 1 ∨ y.1.2 = 2) ∧
  (y.1.2 = 1 ↔
    ((bijoinMarkerSet G r lead y.1.1 3).Nonempty ∧ bijoinBagAdj G r lead x.1 (y.1.1, 3)) ∨
    (¬ (bijoinMarkerSet G r lead y.1.1 3).Nonempty ∧ ¬ bijoinBagAdj G r lead x.1 (y.1.1, 4)))

/-- Upward reachability between `X`-markers along `T`, defined solely from the relations of
`bijoinDecompStruct G r lead`. -/
def BijoinReaches (lead : (bijoinLaminar G r).Node → V) (x y : BijoinNode G r) : Prop :=
  Relation.ReflTransGen (BijoinStepUp G r lead) x y

/-- Exact characterization of one upward routing step: for `u ∈ bijoinMarkerSet c k`, the
structural `Y0`/`Y1` test in `(T, F)` holds iff `u ∈ bijoinX0 p`. -/
private theorem bijoinStepUp_cond_iff {lead : (bijoinLaminar G r).Node → V}
    (hlead : ∀ N, lead N ∈ N.1) {c p : (bijoinLaminar G r).Node}
    (hcp : (bijoinLaminar G r).laminarTree.IsChild c p)
    (hp : p ≠ (bijoinLaminar G r).laminarTree.root)
    {k : Fin 5} (hk : k = 1 ∨ k = 2) {u : V} (hu : u ∈ bijoinMarkerSet G r lead c k) :
    (((bijoinMarkerSet G r lead p 3).Nonempty ∧ bijoinBagAdj G r lead (c, k) (p, 3)) ∨
      (¬ (bijoinMarkerSet G r lead p 3).Nonempty ∧ ¬ bijoinBagAdj G r lead (c, k) (p, 4))) ↔
      u ∈ bijoinX0 G r lead p := by
  have hup : u ∈ p.1 := hcp.desc (by rcases hk with rfl | rfl <;> exact hu.1)
  have hbag3 : BijoinInSameBag G r (c, k) (p, 3) :=
    Or.inr (Or.inl ⟨hcp, hp, hk, Or.inl rfl⟩)
  have hbag4 : BijoinInSameBag G r (c, k) (p, 4) :=
    Or.inr (Or.inl ⟨hcp, hp, hk, Or.inr rfl⟩)
  by_cases hY0 : (bijoinMarkerSet G r lead p 3).Nonempty
  · rcases hY0 with ⟨v₀, hv₀⟩
    have hv₀out : v₀ ∉ p.1 := hv₀.1
    have hv₀adj : G.Adj (lead p) v₀ := hv₀.2
    have hcond : (((bijoinMarkerSet G r lead p 3).Nonempty ∧ bijoinBagAdj G r lead (c, k) (p, 3)) ∨
        (¬ (bijoinMarkerSet G r lead p 3).Nonempty ∧ ¬ bijoinBagAdj G r lead (c, k) (p, 4))) ↔
        G.Adj u v₀ := by
      simp only [show (bijoinMarkerSet G r lead p 3).Nonempty from ⟨v₀, hv₀⟩, true_and,
        not_true_eq_false, false_and, or_false]
      exact bijoinBagAdj_iff_of_mem G r hlead hbag3 hu hv₀
    refine hcond.trans ⟨fun huv₀ ↦ ?_, fun hu0 ↦ (hu0.2 v₀ hv₀out).2 hv₀adj⟩
    by_contra hnot0
    have hnot : ¬ G.Adj (lead p) v₀ :=
      (bijoinX1_adj_iff G r hlead hp ⟨hup, fun h ↦ hnot0 ⟨hup, h⟩⟩ hv₀out).1 huv₀
    exact hnot hv₀adj
  · have hneU : p.1 ≠ Finset.univ := fun h ↦ hp (Subtype.ext h)
    obtain ⟨v₀, hv₀out⟩ : ∃ v₀ : V, v₀ ∉ p.1 := by
      by_contra hall; push Not at hall
      exact hneU (Finset.eq_univ_iff_forall.2 hall)
    have hv₀nadj : ¬ G.Adj (lead p) v₀ := fun hadj ↦ hY0 ⟨v₀, hv₀out, hadj⟩
    have hv₀4 : v₀ ∈ bijoinMarkerSet G r lead p 4 := ⟨hv₀out, hv₀nadj⟩
    have hcond : (((bijoinMarkerSet G r lead p 3).Nonempty ∧ bijoinBagAdj G r lead (c, k) (p, 3)) ∨
        (¬ (bijoinMarkerSet G r lead p 3).Nonempty ∧ ¬ bijoinBagAdj G r lead (c, k) (p, 4))) ↔
        ¬ G.Adj u v₀ := by
      simp only [hY0, false_and, not_false_eq_true, true_and, false_or]
      exact (bijoinBagAdj_iff_of_mem G r hlead hbag4 hu hv₀4).not
    refine hcond.trans ⟨fun hnadj ↦ ?_, fun hu0 hadj ↦ hv₀nadj ((hu0.2 v₀ hv₀out).1 hadj)⟩
    by_contra hnot0
    exact hnadj ((bijoinX1_adj_iff G r hlead hp ⟨hup, fun h ↦ hnot0 ⟨hup, h⟩⟩ hv₀out).2 hv₀nadj)

/-- **Exact graph reconstruction from the bi-join decomposition** (`main.tex:234, 571`):
for any distinct vertices `u ≠ v`, `G.Adj u v` holds iff their leaf `X0`-markers climb along
`BijoinReaches` to two `X`-markers in the same bag that are adjacent in `bagAdj`. -/
theorem adj_iff_of_bijoinDecomp {lead : (bijoinLaminar G r).Node → V}
    (hlead : ∀ N, lead N ∈ N.1) (hlead_leaf : ∀ u : V, lead ((bijoinLaminar G r).leafEmb u) = u)
    {u v : V} (huv : u ≠ v) :
    let L := bijoinLaminar G r
    let T := L.laminarTree
    have hu_ne : L.leafEmb u ≠ T.root := fun h ↦ by
      have hu_eq : ({u} : Finset V) = Finset.univ := congrArg Subtype.val h
      exact huv (Finset.mem_singleton.1 (hu_eq ▸ Finset.mem_univ v)).symm
    have hv_ne : L.leafEmb v ≠ T.root := fun h ↦ by
      have hv_eq : ({v} : Finset V) = Finset.univ := congrArg Subtype.val h
      exact huv (Finset.mem_singleton.1 (hv_eq ▸ Finset.mem_univ u))
    let lu : BijoinNode G r := ⟨(L.leafEmb u, 1), Or.inr hu_ne⟩
    let lv : BijoinNode G r := ⟨(L.leafEmb v, 1), Or.inr hv_ne⟩
    G.Adj u v ↔
      ∃ x y : BijoinNode G r,
        BijoinReaches G r lead lu x ∧ BijoinReaches G r lead lv y ∧
        (x.1.2 = 1 ∨ x.1.2 = 2) ∧ (y.1.2 = 1 ∨ y.1.2 = 2) ∧
        bijoinBagAdj G r lead x.1 y.1 := by
  intro L T hu_ne hv_ne lu lv
  constructor
  · intro huv_adj
    let C : Finset L.Node := Finset.univ.filter fun N : L.Node ↦ u ∈ N.1 ∧ v ∈ N.1
    have hCne : C.Nonempty := ⟨T.root, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_univ u, Finset.mem_univ v⟩⟩
    obtain ⟨p, hpC, hpMin⟩ := Finset.exists_min_image C (fun N : L.Node ↦ N.1.card) hCne
    have hpuv := (Finset.mem_filter.1 hpC).2
    have hpInner : T.IsInner p :=
      T.isInner_iff_exists_properDesc.2 ⟨L.leafEmb u, T.properDesc_iff.2
        ⟨(L.desc_leafEmb_iff u p).2 hpuv.1, fun h ↦ by
          have hp_eq : p.1 = {u} := congrArg Subtype.val h.symm
          rw [hp_eq] at hpuv
          exact huv (Finset.mem_singleton.1 hpuv.2).symm⟩⟩
    obtain ⟨c₁, hc₁p, huc₁⟩ := L.exists_child_mem hpInner hpuv.1
    obtain ⟨c₂, hc₂p, hvc₂⟩ := L.exists_child_mem hpInner hpuv.2
    have hne : c₁ ≠ c₂ := by
      intro heq
      have hc₁C : c₁ ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, huc₁, heq ▸ hvc₂⟩
      have hle : p.1.card ≤ c₁.1.card := hpMin c₁ hc₁C
      have hlt : c₁.1.card < p.1.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨hc₁p.desc, fun h ↦ hc₁p.ne (Subtype.ext h)⟩)
      omega
    have hclimb : ∀ (w : V) (hw_ne : L.leafEmb w ≠ T.root) (c : L.Node),
        c ≠ T.root → w ∈ c.1 →
        ∃ x : BijoinNode G r, x.1.1 = c ∧ (x.1.2 = 1 ∨ x.1.2 = 2) ∧
          w ∈ bijoinMarkerSet G r lead c x.1.2 ∧
          BijoinReaches G r lead ⟨(L.leafEmb w, 1), Or.inr hw_ne⟩ x := by
      intro w hw_ne c hc_ne hwc
      have hgen : ∀ d : ℕ, ∀ a : L.Node, T.desc a c → w ∈ a.1 →
          T.depth a - T.depth c = d →
          ∀ x : BijoinNode G r, x.1.1 = a → (x.1.2 = 1 ∨ x.1.2 = 2) →
            w ∈ bijoinMarkerSet G r lead a x.1.2 →
            ∃ y : BijoinNode G r, y.1.1 = c ∧ (y.1.2 = 1 ∨ y.1.2 = 2) ∧
              w ∈ bijoinMarkerSet G r lead c y.1.2 ∧ BijoinReaches G r lead x y := by
        intro d
        induction d with
        | zero =>
          intro a hac _ hd x hxa hxk hwm
          have haeq : a = c := by
            by_contra hane
            have hlt := T.depth_lt_of_properDesc (T.properDesc_iff.2 ⟨hac, hane⟩)
            omega
          subst haeq
          exact ⟨x, hxa, hxk, hwm, Relation.ReflTransGen.refl⟩
        | succ d ih =>
          intro a hac hwa hd x hxa hxk hwm
          have hane : a ≠ c := fun h ↦ by rw [h, Nat.sub_self] at hd; omega
          have haroot : a ≠ T.root := fun h ↦
            hane (T.desc_antisymm hac (h ▸ T.desc_root c))
          let a' := T.parent a
          have haa' : T.IsChild a a' := T.isChild_parent haroot
          have ha'c : T.desc a' c := by
            rcases T.anc_total haa'.desc hac with h1 | h2
            · exact h1
            · rcases haa'.between hac h2 with h | h
              · exact (hane h.symm).elim
              · exact h ▸ T.desc_refl a'
          have ha'root : a' ≠ T.root := fun h ↦
            hc_ne (T.desc_antisymm (T.desc_root c) (h ▸ ha'c))
          let k' : Fin 5 := by
            classical
            exact if w ∈ bijoinX0 G r lead a' then 1 else 2
          have hk' : k' = 1 ∨ k' = 2 := by
            classical
            by_cases h0 : w ∈ bijoinX0 G r lead a' <;> simp [k', h0]
          have hwm' : w ∈ bijoinMarkerSet G r lead a' k' := by
            classical
            by_cases h0 : w ∈ bijoinX0 G r lead a'
            · simp only [k', h0, ↓reduceIte]; exact h0
            · simp only [k', h0, ↓reduceIte]; exact ⟨haa'.desc hwa, fun h ↦ h0 ⟨haa'.desc hwa, h⟩⟩
          let x' : BijoinNode G r := ⟨(a', k'), Or.inr ha'root⟩
          have hstep : BijoinStepUp G r lead x x' := by
            refine ⟨hxa.symm ▸ haa', ha'root, hxk, hk', ?_⟩
            have hiff := bijoinStepUp_cond_iff G r hlead haa' ha'root hxk hwm
            have hcond_eq :
                (((bijoinMarkerSet G r lead a' 3).Nonempty ∧
                    bijoinBagAdj G r lead x.1 (a', 3)) ∨
                  (¬ (bijoinMarkerSet G r lead a' 3).Nonempty ∧
                    ¬ bijoinBagAdj G r lead x.1 (a', 4))) ↔
                  w ∈ bijoinX0 G r lead a' := by
              have hxpair : x.1 = (a, x.1.2) := Prod.ext hxa rfl
              rw [hxpair]; exact hiff
            rw [hcond_eq]
            classical
            change k' = 1 ↔ _
            by_cases h0 : w ∈ bijoinX0 G r lead a' <;> simp [k', h0]
          have hda : T.depth a = T.depth a' + 1 := T.depth_of_isChild haa'
          have hd' : T.depth a' - T.depth c = d := by
            have hle := T.depth_le_of_desc ha'c; omega
          obtain ⟨y, hyc, hyk, hyw, hreach⟩ := ih a' ha'c (haa'.desc hwa) hd' x' rfl hk' hwm'
          exact ⟨y, hyc, hyk, hyw, Relation.ReflTransGen.head hstep hreach⟩
      exact hgen _ (L.leafEmb w) ((L.desc_leafEmb_iff w c).2 hwc) (Finset.mem_singleton_self w)
        rfl ⟨(L.leafEmb w, 1), Or.inr hw_ne⟩ rfl (Or.inl rfl)
        ⟨Finset.mem_singleton_self w, fun z _ ↦ by rw [hlead_leaf w]⟩
    have hc₁_ne : c₁ ≠ T.root := fun h ↦
      hc₁p.ne (T.desc_antisymm hc₁p.desc (h ▸ T.desc_root p))
    have hc₂_ne : c₂ ≠ T.root := fun h ↦
      hc₂p.ne (T.desc_antisymm hc₂p.desc (h ▸ T.desc_root p))
    obtain ⟨x, hxc₁, hxk, hux, hrx⟩ := hclimb u hu_ne c₁ hc₁_ne huc₁
    obtain ⟨y, hyc₂, hyk, hvy, hry⟩ := hclimb v hv_ne c₂ hc₂_ne hvc₂
    refine ⟨x, y, hrx, hry, hxk, hyk, ?_, u, hxc₁.symm ▸ hux, v, hyc₂.symm ▸ hvy, huv_adj⟩
    exact Or.inl ⟨hxc₁.symm ▸ hyc₂.symm ▸ hne, ⟨p, hxc₁.symm ▸ hc₁p, hyc₂.symm ▸ hc₂p⟩, hxk, hyk⟩
  · rintro ⟨x, y, hrx, hry, hxk, hyk, hbag⟩
    have hpres : ∀ (w : V) (hw_ne : L.leafEmb w ≠ T.root) (z : BijoinNode G r),
        BijoinReaches G r lead ⟨(L.leafEmb w, 1), Or.inr hw_ne⟩ z →
        w ∈ bijoinMarkerSet G r lead z.1.1 z.1.2 := fun w hw_ne z hz ↦ by
      induction hz with
      | refl => exact ⟨Finset.mem_singleton_self w, fun t _ ↦ by rw [hlead_leaf w]⟩
      | @tail a b _ hstep ih =>
        rcases hstep with ⟨hab, hbr, hak, hbk, hiff⟩
        have hcond := bijoinStepUp_cond_iff G r hlead hab hbr hak ih
        have hapair : a.1 = (a.1.1, a.1.2) := Prod.ext rfl rfl
        have hiff' : b.1.2 = 1 ↔ w ∈ bijoinX0 G r lead b.1.1 := by
          rw [hiff, hapair]; exact hcond
        rcases hbk with hb1 | hb2
        · rw [hb1]; exact hiff'.1 hb1
        · rw [hb2]
          have hnot0 : w ∉ bijoinX0 G r lead b.1.1 := fun h ↦ by
            have := hiff'.2 h; rw [hb2] at this; exact absurd this (by decide)
          have hwb : w ∈ b.1.1.1 :=
            hab.desc (by rcases hak with h | h <;> rw [h] at ih <;> exact ih.1)
          exact ⟨hwb, fun h ↦ hnot0 ⟨hwb, h⟩⟩
    have hux := hpres u hu_ne x hrx
    have hvy := hpres v hv_ne y hry
    exact (bijoinBagAdj_iff_of_mem G r hlead hbag.1 hux hvy).1 hbag

end BijoinDecompStruct

end Papers.arxiv_2512_02617
